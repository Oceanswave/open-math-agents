import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue170:indexMoment 170=178529334863:=by
  have val:weightedPopulation 24 10198525 (lowWord 10198525 170)=51826421653687:=by decide +kernel
  have e:=mixed_index_moment (r:=170) (b:=10198525) (k:=25) (h:=2) (start:=10198523) (E:=24)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper25
  rw [val] at e
  exact e
#print axioms residue170
end FourthKernel.Moments.MixedRows
