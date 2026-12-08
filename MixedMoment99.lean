import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue99:indexMoment 99=1774504101852:=by
  have val:weightedPopulation 22 3211149 (lowWord 3211149 99)=3381233242674:=by decide +kernel
  have e:=mixed_index_moment (r:=99) (b:=3211149) (k:=18) (h:=0) (start:=3211149) (E:=22)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper18
  rw [val] at e
  exact e
#print axioms residue99
end FourthKernel.Moments.MixedRows
