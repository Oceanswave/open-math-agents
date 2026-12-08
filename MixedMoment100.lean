import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue100:indexMoment 100=2655673451489:=by
  have val:weightedPopulation 22 3819727 (lowWord 3819727 100)=4639481815912:=by decide +kernel
  have e:=mixed_index_moment (r:=100) (b:=3819727) (k:=19) (h:=0) (start:=3819727) (E:=22)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper19
  rw [val] at e
  exact e
#print axioms residue100
end FourthKernel.Moments.MixedRows
