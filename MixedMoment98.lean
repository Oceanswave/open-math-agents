import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue98:indexMoment 98=1192397185364:=by
  have val:weightedPopulation 22 2625876 (lowWord 2625876 98)=2255213885386:=by decide +kernel
  have e:=mixed_index_moment (r:=98) (b:=2625876) (k:=17) (h:=0) (start:=2625876) (E:=22)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper17
  rw [val] at e
  exact e
#print axioms residue98
end FourthKernel.Moments.MixedRows
