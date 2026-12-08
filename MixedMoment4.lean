import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue4:indexMoment 4=1753037943321:=by
  have val:weightedPopulation 22 3211152 (lowWord 3211152 4)=3402709034655:=by decide +kernel
  have e:=mixed_index_moment (r:=4) (b:=3211152) (k:=18) (h:=3) (start:=3211149) (E:=22)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper18
  rw [val] at e
  exact e
#print axioms residue4
end FourthKernel.Moments.MixedRows
