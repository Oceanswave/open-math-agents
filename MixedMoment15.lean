import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue15:indexMoment 15=238936909288:=by
  have val:weightedPopulation 21 1625473 (lowWord 1625473 15)=1082143514840:=by decide +kernel
  have e:=mixed_index_moment (r:=15) (b:=1625473) (k:=13) (h:=3) (start:=1625470) (E:=21)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper13
  rw [val] at e
  exact e
#print axioms residue15
end FourthKernel.Moments.MixedRows
