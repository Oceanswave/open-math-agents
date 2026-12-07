import LockJumpTo5000000
import RationalGapExponent2857895
import CompactCellExclusion
import SignedBisection
import FixedPointBinaryDigits
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump MinkowskiSeparation.Bisection MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem unique_live_5000000 : UniqueAt 5000000 cell5000000.j:=(locked_depth locked5000000 (by decide +kernel)).2
theorem fixed_digits_5000000 {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (inside:x∈MinkowskiSeparation.Bisection.cell 16 27549) (fix:f x=x) : ⌊(2:ℝ)^5000000*x⌋₊=cell5000000.j:=by
  obtain ⟨i,hi,loc,active⟩:=fixed_live hf inside fix 5000000
  have eq:=unique_live_5000000 i hi active
  obtain ⟨l,r⟩:=mem_cell.mp loc
  rw [←eq]
  have lower:=MinkowskiSeparation.Bisection.unit inside
  apply (Nat.floor_eq_iff (mul_nonneg (by positivity) lower.1.le)).mpr
  refine ⟨l,lt_of_le_of_ne r ?_⟩
  intro same
  apply Orbit.no_left_dyadic hf lower fix 5000000 (i+1)
  apply (eq_div_iff (by positivity : (2:ℝ)^5000000≠0)).mpr
  rw [mul_comm,Nat.cast_add,Nat.cast_one];exact same
#print axioms unique_live_5000000
#print axioms fixed_digits_5000000
#print axioms MinkowskiSeparation.Jump.global2857895
#print axioms MinkowskiSeparation.Jump.local2857895
end MinkowskiSeparation.CenterGrowth
