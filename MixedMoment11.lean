import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue11:indexMoment 11=75928338342:=by
  have val:weightedPopulation 21 1796974 (lowWord 1796974 11)=1538628541509:=by decide +kernel
  have e:=mixed_index_moment (r:=11) (b:=1796974) (k:=11) (h:=0) (start:=1796974) (E:=21)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper11
  rw [val] at e
  exact e
#print axioms residue11
end FourthKernel.Moments.MixedRows
