import FixedPointTangencies
import OutwardRationalCovers
import FullFiveEquivalence
open private MinkowskiSeparation.Bisection.six_of_two from FullFiveEquivalence
open private MinkowskiSeparation.Bisection.seed_open from FixedPointTangencies
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

def signedCover (f:ℝ→ℝ) (Q:ℕ) (dir:Bool):Prop:=
  ∃ S:Finset (ℚ⊕(ℕ×ℕ)),Icc (5/12:ℝ) (3/7) ⊆ ⋃ v∈S,sidedArc f Q dir v

theorem signed_cover_iff (f:ℝ→ℝ) (Q:ℕ) (dir:Bool):
    signedCover f Q dir ↔ ∀ x∈Icc (5/12:ℝ) (3/7),∃ v,x∈sidedArc f Q dir v:=by
  constructor
  · rintro ⟨S,cover_⟩ x wx
    obtain ⟨v,hit⟩:=mem_iUnion.mp (cover_ wx)
    obtain ⟨_,ok⟩:=mem_iUnion.mp hit
    exact ⟨v,ok⟩
  · intro cover_
    apply isCompact_Icc.elim_finite_subcover (sidedArc f Q dir) (open_sided f Q dir)
    intro x wx
    exact mem_iUnion.mpr (cover_ x wx)

theorem missing_side_of_two {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (two:twoLower f):
    ∃ Q:ℕ,∃ dir:Bool,¬signedCover f Q dir:=by
  obtain ⟨a,wa,b,wb,ab,fa,fb⟩:=two
  have half {z:ℝ} (w:z∈Ioo (5/12:ℝ) (3/7)):z∈Ioo (0:ℝ) (1/2):=⟨by linarith only [w.1],by linarith only [w.2]⟩
  obtain ⟨x,wx,fx,e,ep,side⟩:=MinkowskiSeparation.inward_fixed hf (half wa) (half wb) ab fa fb
  have seed:x∈Icc (5/12:ℝ) (3/7):=⟨wa.1.le.trans wx.1,wx.2.trans wb.2.le⟩
  have unit:x∈Icc (0:ℝ) 1:=⟨by linarith only [seed.1],by linarith only [seed.2]⟩
  obtain ⟨Q,near⟩:=good_approximants_eventually_inside (x:=x) (a:=x-e) (b:=x+e) ⟨by linarith only [ep],by linarith only [ep]⟩
  have test (dir:Bool) (w:if dir then ∀ t:ℝ,x < t → t < x+e → f t≤t else ∀ t:ℝ,x-e < t → t < x → t≤f t):¬signedCover f Q dir:=by
    intro cover_
    obtain ⟨v,hit⟩:=(signed_cover_iff f Q dir).mp cover_ x seed
    cases v with
    | inl r=>exact fixed_outside_drift hf unit fx r hit
    | inr v=>
      obtain ⟨p,q⟩:=v
      obtain ⟨big,_,close,sgn⟩:=signed_conditions.mp hit
      have both:=near p q big close.le
      cases dir with
      | false=>exact (not_lt_of_ge (w _ both.1 sgn.1)) sgn.2
      | true=>exact (not_lt_of_ge (w _ sgn.1 both.2)) sgn.2
  rcases side with L|R
  · exact ⟨Q,false,test false L⟩
  · exact ⟨Q,true,test true R⟩

theorem unique_iff_signed_covers {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    ¬twoLower f ↔ ∀ Q:ℕ,∀ dir:Bool,signedCover f Q dir:=by
  constructor
  · intro unique Q dir;exact (signed_cover_iff f Q dir).mpr (fun _=>cover_if_unique hf unique Q dir)
  · intro all_ two
    obtain ⟨Q,dir,no⟩:=missing_side_of_two hf two
    exact no (all_ Q dir)

theorem five_iff_signed_covers : (type_of% @OMA.S_oeis_a048820.main) ↔
    ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ Q:ℕ,∀ dir:Bool,signedCover f Q dir:=by
  constructor
  · intro five f hf
    apply (unique_iff_signed_covers hf).mp
    rintro ⟨a,wa,b,wb,ab,fa,fb⟩
    obtain ⟨fin,card⟩:=five f hf
    have half {z:ℝ} (w:z∈Ioo (5/12:ℝ) (3/7)):z∈Ioo (0:ℝ) (1/2):=⟨by linarith only [w.1],by linarith only [w.2]⟩
    have six:=MinkowskiSeparation.Bisection.six_of_two hf (half wa) (half wb) fa fb ab.ne fin
    omega
  · intro covers
    apply Bisection.five_iff.mpr
    let hf:=MinkowskiConstruction.exists_question
    apply (Bisection.lower_uniqueness_iff hf).mp
    intro a wa b wb fa fb
    have A:=MinkowskiSeparation.Bisection.seed_open (Bisection.lower_seed hf wa fa)
    have B:=MinkowskiSeparation.Bisection.seed_open (Bisection.lower_seed hf wb fb)
    have no:¬twoLower _ :=(unique_iff_signed_covers hf).mpr (covers _ hf)
    rcases lt_trichotomy a b with lt|eq|gt
    · exact False.elim (no ⟨a,A,b,B,lt,fa,fb⟩)
    · exact eq
    · exact False.elim (no ⟨b,B,a,A,gt,fb,fa⟩)

#print axioms signed_cover_iff
#print axioms missing_side_of_two
#print axioms unique_iff_signed_covers
#print axioms five_iff_signed_covers
end MinkowskiSeparation.MixedGrowth.Chords

