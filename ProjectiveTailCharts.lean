import SurvivingWordSupport
import GraphSupportUniqueness
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

def oddsBox (s : Box) : Box := ⟨s.a,s.b-s.a,s.c,s.d-s.c,s.j,s.m⟩

theorem proper_mesh (n i : ℕ) (fit : i < 2^n) :
    (mesh n i).a < (mesh n i).b ∧ (mesh n i).c ≤ (mesh n i).d := by
  induction n generalizing i with
  | zero=>have eq:i=0:=by simpa using fit
          subst i;decide
  | succ n ih=>
    have h:i/2 < 2^n:=by rw [pow_succ] at fit;omega
    have p:=ih _ h
    rcases Nat.mod_two_eq_zero_or_one i with even|odd
    · have eq:i=2*(i/2):=by omega
      conv => lhs;lhs;rw [eq,mesh_left]
      rw [show mesh (n+1) i=(mesh n (i/2)).left by nth_rw 1 [eq];exact mesh_left ..]
      change _ ∧ (mesh n (i/2)).a+(mesh n (i/2)).c ≤ (mesh n (i/2)).b+(mesh n (i/2)).d
      exact ⟨p.1,by omega⟩
    · rw [show mesh (n+1) i=(mesh n (i/2)).right by nth_rw 1 [show i=2*(i/2)+1 by omega];exact mesh_right ..]
      exact ⟨Nat.add_lt_add_of_lt_of_le p.1 p.2,p.2⟩

theorem odds_det {s : Box} (proper : s.a < s.b ∧ s.c ≤ s.d) (unit : s.b*s.c=s.a*s.d+1) :
    (oddsBox s).b*(oddsBox s).c=(oddsBox s).a*(oddsBox s).d+1 := by
  change (s.b-s.a)*s.c=s.a*(s.d-s.c)+1
  have l:=Nat.sub_add_cancel proper.1.le
  have r:=Nat.sub_add_cancel proper.2
  nlinarith only [unit,congrArg (fun k:ℕ=>k*s.c) l,congrArg (fun k:ℕ=>s.a*k) r]

theorem odds_ray {s : Box} (proper : s.a < s.b ∧ s.c ≤ s.d) {u : ℝ} (up : 0 ≤ u) :
    ray s u ∈ Ico (0:ℝ) 1 ∧ ray (oddsBox s) u=projective (ray s u) := by
  let A:ℝ:=s.a+s.c*u
  let B:ℝ:=s.b+s.d*u
  have a:0 ≤ A:=by dsimp[A];positivity
  have gt:(s.a:ℝ) < s.b:=by exact_mod_cast proper.1
  have ge:(s.c:ℝ) ≤ s.d:=by exact_mod_cast proper.2
  have ab:A < B:=add_lt_add_of_lt_of_le gt (mul_le_mul_of_nonneg_right ge up)
  have bp:=a.trans_lt ab
  have repr:ray s u=A/B:=by simp [ray,Chart.frac,A,B]
  have v:A/B < 1:=(div_lt_one bp).mpr ab
  refine ⟨⟨repr ▸ div_nonneg a bp.le,repr ▸ v⟩,?_⟩
  have repr':ray (oddsBox s) u=A/(B-A):=by
    simp only [ray,Chart.frac,oddsBox,mul_one,Nat.cast_sub proper.1.le,Nat.cast_sub proper.2,A,B]
    congr 1 <;> ring
  rw [repr',repr,projective]
  apply (div_eq_div_iff (sub_pos.mpr ab).ne' (sub_pos.mpr v).ne').mpr
  field_simp [bp.ne']
  <;> ring

theorem supported_tail_secants {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {x z : ℝ}
    {s : Box} {scale_ : ℝ} (reach : Jump.Reach s) (proper : s.a < s.b ∧ s.c ≤ s.d)
    (unit : s.b*s.c=s.a*s.d+1) (zp : 0 < z) (atX : ray s z=x)
    (positive : 0 < scale_) (upper : Supports (ordinate f) (projective x) scale_) :
    SecantSupport (fun v=>ordinate f v/scale_) (oddsBox s) z := by
  intro r rp
  have chart (v : ℝ) (vp : 0 ≤ v) :
      (s.m:ℝ)*ordinate f (ray (oddsBox s) v)=s.j+ordinate f v := by
    obtain ⟨inside,eq⟩:=odds_ray proper vp
    have val:=Chart.reach_conjugacy reach f hf 1 v (by norm_num) vp (by linarith)
    change (s.m:ℝ)*f (rayUnit (ray (oddsBox s) v))=s.j+ordinate f v
    rw [eq,Rotation.rayUnit_projective inside.1 inside.2]
    exact val
  have old:=odds_ray proper zp.le
  have now:=odds_ray proper rp
  have zroot:ray (oddsBox s) z=projective x:=old.2.trans (congrArg projective atX)
  have rr:0 ≤ ray (oddsBox s) r:=now.2 ▸ div_nonneg now.1.1 (sub_pos.mpr now.1.2).le
  have ch:=upper (ray (oddsBox s) r) rr
  rw [←zroot] at ch
  have bw:0 < ((oddsBox s).b:ℝ):=by exact_mod_cast Nat.sub_pos_of_lt proper.1
  have wr:0 < weight (oddsBox s) r:=by unfold weight;positivity
  have wz:0 < weight (oddsBox s) z:=by unfold weight;positivity
  rw [ray_difference (odds_det proper unit) wr.ne' wz.ne'] at ch
  have gain:=mul_le_mul_of_nonneg_left ch (Nat.cast_nonneg (α:=ℝ) s.m)
  have dx:ordinate f r-ordinate f z ≤ (s.m:ℝ)*(scale_*((r-z)/(weight (oddsBox s) r*weight (oddsBox s) z))):=by
    linarith only [gain,chart r rp,chart z zp.le]
  rw [←sub_div]
  apply (div_le_iff₀ positive).mpr
  change _ ≤ ((s.m:ℝ)/(weight (oddsBox s) r*weight (oddsBox s) z)*(r-z))*scale_
  convert dx using 1 <;> ring

#print axioms odds_ray
#print axioms supported_tail_secants
end MinkowskiSeparation.MixedGrowth.Chords

