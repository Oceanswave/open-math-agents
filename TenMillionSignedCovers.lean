import SignedWitnessPair
import FixedAndRational10000000
import LowerFixedBisection
import QuestionImageHeight
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MinkowskiSeparation.Bisection MinkowskiSeparation.Jump MinkowskiSeparation.CenterGrowth
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem fixed_farey_ten {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x):insideFarey cell10000000 x:=by
  have nd:Nondyadic (f x):=by rw [fx];exact Orbit.no_left_dyadic hf half fx
  have unit:x∈Icc (0:ℝ) 1:=⟨half.1.le,by linarith only [half.2]⟩
  have hi:0≤f x:=by rw [fx];exact half.1.le
  obtain ⟨_,loc⟩:=located_address hf unit hi nd 10000000
  have index:address (f x) 10000000=cell10000000.j:=by rw [fx];exact fixed_digits_10000000 hf (Bisection.lower_seed hf half fx) fx
  rw [index,←(locked_depth locked10000000 (n:=10000000) rfl).1] at loc
  exact loc

def signedPairData (s:Box) (Q:ℕ):Prop:=
  let p:=s.a-s.c
  let q:=s.b-s.d
  s.a=p+s.c ∧ s.b=q+s.d ∧ Q < q ∧ Q < s.d ∧ q < s.d ∧
    q*s.c=p*s.d+1 ∧ 5*q < 12*p ∧ 7*p < 3*q ∧ 5*s.d < 12*s.c ∧ 7*s.c < 3*s.d

theorem box_to_signed_covers {s:Box} {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {Q:ℕ}
    (data_:signedPairData s Q) (traps:∀ x∈Ioo (0:ℝ) (1/2),f x=x → insideFarey s x):
    ∀ dir:Bool,signedCover f Q dir:=by
  let p:=s.a-s.c
  let q:=s.b-s.d
  obtain ⟨ha,hb,qa,da,qd,det,al,ar,cl,cr⟩:=data_
  have as_:s.a=p+s.c:=ha
  have bs_:s.b=q+s.d:=hb
  have P:0<(q:ℝ):=by exact_mod_cast (show 0<q from Nat.zero_lt_of_lt qa)
  have D:0<(s.d:ℝ):=by exact_mod_cast (Nat.zero_lt_of_lt da)
  have fit {m k:ℕ} (K:0<(k:ℝ)) (l:5*k<12*m) (r:7*m<3*k):(m:ℝ)/k∈Ioo (5/12:ℝ) (3/7):=by
    have l':5*(k:ℝ)<12*m:=by exact_mod_cast l
    have r':7*(m:ℝ)<3*k:=by exact_mod_cast r
    exact ⟨(div_lt_div_iff₀ (by norm_num) K).mpr (by linarith only [l']),(div_lt_div_iff₀ K (by norm_num)).mpr (by linarith only [r'])⟩
  apply parent_covers (p:=p) (q:=q) hf qa da qd det (fit P al ar) (fit D cl cr)
  intro x wx fx
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith only [wx.1],by linarith only [wx.2]⟩
  obtain ⟨L,R⟩:=traps x half fx
  rw [as_,bs_] at L
  have sum:0<((q+s.d:ℕ):ℝ):=by push_cast;positivity
  refine ⟨(div_le_iff₀ sum).mpr L,((le_div_iff₀ D).mpr R).lt_of_ne ?_⟩
  intro eq
  apply Orbit.left_irrational hf half fx
  exact ⟨(s.c:ℚ)/s.d,by push_cast;exact eq.symm⟩

private theorem pair_data_ten:signedPairData cell10000000 (2^5716230):=by
  unfold signedPairData
  decide +kernel

theorem signed_covers_through_ten {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {Q:ℕ} (limit:Q≤2^5716230):
    ∀ dir:Bool,signedCover f Q dir:=by
  apply box_to_signed_covers (s:=cell10000000) hf _ (fun _=>fixed_farey_ten hf)
  obtain ⟨a,b,q,d,other⟩:=pair_data_ten
  exact ⟨a,b,limit.trans_lt q,limit.trans_lt d,other⟩

#print axioms fixed_farey_ten
#print axioms box_to_signed_covers
#print axioms signed_covers_through_ten
end MinkowskiSeparation.MixedGrowth.Chords

