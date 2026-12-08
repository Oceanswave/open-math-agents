import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue163:indexMoment 163=1774507803077:=by
  have val:weightedPopulation 22 3211151 (lowWord 3211151 163)=3381235963748:=by decide +kernel
  have e:=mixed_index_moment (r:=163) (b:=3211151) (k:=18) (h:=2) (start:=3211149) (E:=22)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper18
  rw [val] at e
  exact e
#print axioms residue163
end FourthKernel.Moments.MixedRows
