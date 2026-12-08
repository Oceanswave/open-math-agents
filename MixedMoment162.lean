import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue162:indexMoment 162=1192400213247:=by
  have val:weightedPopulation 22 2625878 (lowWord 2625878 162)=2255216109256:=by decide +kernel
  have e:=mixed_index_moment (r:=162) (b:=2625878) (k:=17) (h:=2) (start:=2625876) (E:=22)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper17
  rw [val] at e
  exact e
#print axioms residue162
end FourthKernel.Moments.MixedRows
