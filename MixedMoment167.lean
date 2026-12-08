import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue167:indexMoment 167=6347285012582:=by
  have val:weightedPopulation 23 6470464 (lowWord 6470464 167)=14586163939834:=by decide +kernel
  have e:=mixed_index_moment (r:=167) (b:=6470464) (k:=22) (h:=2) (start:=6470462) (E:=23)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper22
  rw [val] at e
  exact e
#print axioms residue167
end FourthKernel.Moments.MixedRows
