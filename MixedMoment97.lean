import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue97:indexMoment 97=805315942207:=by
  have val:weightedPopulation 22 2258117 (lowWord 2258117 97)=1744229121579:=by decide +kernel
  have e:=mixed_index_moment (r:=97) (b:=2258117) (k:=16) (h:=0) (start:=2258117) (E:=22)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper16
  rw [val] at e
  exact e
#print axioms residue97
end FourthKernel.Moments.MixedRows
