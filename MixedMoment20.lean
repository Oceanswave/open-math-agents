import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue20:indexMoment 20=1716381657584:=by
  have val:weightedPopulation 22 3211152 (lowWord 3211152 20)=3439365320392:=by decide +kernel
  have e:=mixed_index_moment (r:=20) (b:=3211152) (k:=18) (h:=3) (start:=3211149) (E:=22)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper18
  rw [val] at e
  exact e
#print axioms residue20
end FourthKernel.Moments.MixedRows
