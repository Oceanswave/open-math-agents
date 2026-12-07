import ProjectiveHausdorff
import ProjectiveGroup0Count16Part0
import ProjectiveGroup1Count16Part0
import ProjectiveGroup2Count16Part0
import ProjectiveGroup3Count16Part0
namespace MinkowskiProjective
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
open Finset OMA.S_oeis_a048820
theorem full_capacity : Capacity 18446744073709551615 42 := combine (combine Group0.c1229782938247303441 Group1.c2459706485131855394) (combine Group2.c4919131743461836868 Group3.c9838122906868555912)
theorem all_children {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) (n j : ℕ) :
    (children f n j).card≤42 := by
  classical
  have h:=full_capacity hf n j
  have bits_all : bits 18446744073709551615=range 64:=by decide +kernel
  simpa [active,bits_all,children] using h
theorem projective_fixed_dimension {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) :
    dimH {x∈Set.Icc (0:ℝ) 1 | f x=x} ≤ ENNReal.ofReal (Real.log 42 / Real.log 64) :=
  dimension_from_capacity (by decide : 0<42) (all_children hf)
theorem strict_nine_tenths {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) :
    dimH {x∈Set.Icc (0:ℝ) 1 | f x=x} < ENNReal.ofReal (9/10:ℝ) := by
  apply lt_of_le_of_lt (projective_fixed_dimension hf)
  apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
  apply (div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<64))).mpr
  have pw : (42:ℝ)^10<64^9 := by norm_num
  have lg:=Real.log_lt_log (by positivity) pw
  rw [Real.log_pow,Real.log_pow] at lg
  norm_num at lg
  linarith
theorem many_holes {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) (n j : ℕ) :
    22≤((Finset.range 64) \ children f n j).card := by
  classical
  have inc : children f n j ⊆ range 64:=Finset.filter_subset _ _
  rw [Finset.card_sdiff_of_subset inc,Finset.card_range]
  have h:=all_children hf n j
  omega
#print axioms strict_nine_tenths
#print axioms many_holes
#print axioms all_children
end MinkowskiProjective
