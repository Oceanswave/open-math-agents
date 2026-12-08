import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue164:indexMoment 164=2655677980478:=by
  have val:weightedPopulation 22 3819729 (lowWord 3819729 164)=4639484926378:=by decide +kernel
  have e:=mixed_index_moment (r:=164) (b:=3819729) (k:=19) (h:=2) (start:=3819727) (E:=22)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper19
  rw [val] at e
  exact e
#print axioms residue164
end FourthKernel.Moments.MixedRows
