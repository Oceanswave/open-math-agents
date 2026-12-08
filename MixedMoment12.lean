import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue12:indexMoment 12=89125105983:=by
  have val:weightedPopulation 21 1664574 (lowWord 1664574 12)=1296277362468:=by decide +kernel
  have e:=mixed_index_moment (r:=12) (b:=1664574) (k:=12) (h:=0) (start:=1664574) (E:=21)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper12
  rw [val] at e
  exact e
#print axioms residue12
end FourthKernel.Moments.MixedRows
