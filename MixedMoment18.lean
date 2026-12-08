import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue18:indexMoment 18=779138215620:=by
  have val:weightedPopulation 22 2258120 (lowWord 2258120 18)=1770413622520:=by decide +kernel
  have e:=mixed_index_moment (r:=18) (b:=2258120) (k:=16) (h:=3) (start:=2258117) (E:=22)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper16
  rw [val] at e
  exact e
#print axioms residue18
end FourthKernel.Moments.MixedRows
