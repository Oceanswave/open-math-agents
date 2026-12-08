import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue5:indexMoment 5=2487984179025:=by
  have val:weightedPopulation 22 3819730 (lowWord 3819730 5)=4807182547560:=by decide +kernel
  have e:=mixed_index_moment (r:=5) (b:=3819730) (k:=19) (h:=3) (start:=3819727) (E:=22)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper19
  rw [val] at e
  exact e
#print axioms residue5
end FourthKernel.Moments.MixedRows
