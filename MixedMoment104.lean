import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue104:indexMoment 104=3477340782409:=by
  have val:weightedPopulation 23 7595736 (lowWord 7595736 104)=25370258110571:=by decide +kernel
  have e:=mixed_index_moment (r:=104) (b:=7595736) (k:=23) (h:=0) (start:=7595736) (E:=23)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper23
  rw [val] at e
  exact e
#print axioms residue104
end FourthKernel.Moments.MixedRows
