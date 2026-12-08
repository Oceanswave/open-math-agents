import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue19:indexMoment 19=1160039857406:=by
  have val:weightedPopulation 22 2625879 (lowWord 2625879 19)=2287579090975:=by decide +kernel
  have e:=mixed_index_moment (r:=19) (b:=2625879) (k:=17) (h:=3) (start:=2625876) (E:=22)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper17
  rw [val] at e
  exact e
#print axioms residue19
end FourthKernel.Moments.MixedRows
