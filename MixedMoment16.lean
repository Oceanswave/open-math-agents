import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue16:indexMoment 16=351893315882:=by
  have val:weightedPopulation 21 1737924 (lowWord 1737924 16)=1158295730044:=by decide +kernel
  have e:=mixed_index_moment (r:=16) (b:=1737924) (k:=14) (h:=3) (start:=1737921) (E:=21)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper14
  rw [val] at e
  exact e
#print axioms residue16
end FourthKernel.Moments.MixedRows
