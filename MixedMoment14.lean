import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue14:indexMoment 14=164542207413:=by
  have val:weightedPopulation 21 1664577 (lowWord 1664577 14)=1220865254763:=by decide +kernel
  have e:=mixed_index_moment (r:=14) (b:=1664577) (k:=12) (h:=3) (start:=1664574) (E:=21)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper12
  rw [val] at e
  exact e
#print axioms residue14
end FourthKernel.Moments.MixedRows
