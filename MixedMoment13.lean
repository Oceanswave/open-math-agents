import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue13:indexMoment 13=117199268364:=by
  have val:weightedPopulation 21 1625470 (lowWord 1625470 13)=1203876279351:=by decide +kernel
  have e:=mixed_index_moment (r:=13) (b:=1625470) (k:=13) (h:=0) (start:=1625470) (E:=21)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper13
  rw [val] at e
  exact e
#print axioms residue13
end FourthKernel.Moments.MixedRows
