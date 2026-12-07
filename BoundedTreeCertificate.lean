import LockJumpTo2000005
import FiniteTreeEscape
import BoundedPathEvidence
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem scale : cell2000005.m=2^2000005:=by decide +kernel
theorem unique_at_two_million : UniqueAt 2000005 cell2000005.j:= (locked_depth locked2000005 scale).2
theorem escape286567 {V:ℕ→ℕ→ℕ×ℕ} (h:VertexLaws V) {K:ℕ} (cap:K ≤ 2^286567) :
    EscapeAt V K 2000005 := by
  have verified : 2^286567*cell2000005.m<denMax cell2000005^2:=by unfold denMax;decide +kernel
  exact escape_at locked2000005 scale ((Nat.mul_le_mul_right _ cap).trans_lt verified) h

theorem any_bounded_witness_is_large {z:ℝ} {f:ℝ→ℝ}
    (hf:OMA.S_oeis_a048820.IsMinkowskiQuestionMark f)
    (win:27549 ≤ 65536*z ∧ 65536*z ≤ 27550) (fz:f z=z) {K:ℕ}
    (alln:∀ n i:ℕ,i<2^n → Located n i z → denMax (mesh n i)^2 ≤ K*2^n) :
    2^286567 < K := by
  have mem : z∈Set.Icc (0:ℝ) 1:=⟨by linarith [win.1],by linarith [win.2]⟩
  obtain ⟨i,hi,l,r,il,iu⟩:=MinkowskiLocalSlopes.Mesh.locate hf mem 2000005
  rw [fz] at il iu
  have live : Live (mesh 2000005 i):=by
    apply live_of_track (x:=z)
    have b : 0<((mesh 2000005 i).b:ℝ):=by exact_mod_cast MinkowskiLocalSlopes.Mesh.positive 2000005 i
    have d : 0<((mesh 2000005 i).d:ℝ):=by exact_mod_cast MinkowskiLocalSlopes.Mesh.positive 2000005 (i+1)
    refine ⟨⟨(div_le_iff₀ b).mp l,(le_div_iff₀ d).mp r,?_,?_⟩,?_⟩
    · exact_mod_cast il
    · exact_mod_cast iu
    constructor
    · change 27549*2^2000005 ≤ 65536*(i+1)
      exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right win.1 (by positivity : 0 ≤ (2:ℝ)^2000005),iu] :
        (27549:ℝ)*2^2000005 ≤ 65536*((i:ℝ)+1))
    · change 65536*i ≤ 27550*2^2000005
      exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right win.2 (by positivity : 0 ≤ (2:ℝ)^2000005),il] :
        (65536:ℝ)*i ≤ 27550*(2:ℝ)^2000005)
  have eq:=unique_at_two_million i hi live
  have bound:=alln 2000005 i hi ⟨il,iu⟩
  obtain ⟨box,_⟩:=locked_depth locked2000005 scale
  rw [eq,←box,←scale] at bound
  have exceeded : 2^286567*cell2000005.m<denMax cell2000005^2:=by unfold denMax;decide +kernel
  by_contra! le
  exact (not_lt_of_ge (bound.trans (Nat.mul_le_mul_right _ le))) exceeded
#print axioms unique_at_two_million
#print axioms escape286567
#print axioms any_bounded_witness_is_large
#print axioms bounded_witness
#print axioms bounded_path
#print axioms OMA.R_oeis_a048820_R1_H3_R12.main
end MinkowskiSeparation.CenterGrowth

