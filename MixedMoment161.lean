import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue161:indexMoment 161=805318421698:=by
  have val:weightedPopulation 22 2258119 (lowWord 2258119 161)=1744231158323:=by decide +kernel
  have e:=mixed_index_moment (r:=161) (b:=2258119) (k:=16) (h:=2) (start:=2258117) (E:=22)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper16
  rw [val] at e
  exact e
#print axioms residue161
end FourthKernel.Moments.MixedRows
