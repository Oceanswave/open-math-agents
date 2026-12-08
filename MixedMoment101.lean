import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue101:indexMoment 101=3959596880756:=by
  have val:weightedPopulation 23 4550860 (lowWord 4550860 101)=6395564213614:=by decide +kernel
  have e:=mixed_index_moment (r:=101) (b:=4550860) (k:=20) (h:=0) (start:=4550860) (E:=23)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper20
  rw [val] at e
  exact e
#print axioms residue101
end FourthKernel.Moments.MixedRows
