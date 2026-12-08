import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue106:indexMoment 106=178528344644:=by
  have val:weightedPopulation 24 10198523 (lowWord 10198523 106)=51826402246859:=by decide +kernel
  have e:=mixed_index_moment (r:=106) (b:=10198523) (k:=25) (h:=0) (start:=10198523) (E:=24)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper25
  rw [val] at e
  exact e
#print axioms residue106
end FourthKernel.Moments.MixedRows
