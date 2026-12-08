import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue103:indexMoment 103=6347278733941:=by
  have val:weightedPopulation 23 6470462 (lowWord 6470462 103)=14586157277550:=by decide +kernel
  have e:=mixed_index_moment (r:=103) (b:=6470462) (k:=22) (h:=0) (start:=6470462) (E:=23)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper22
  rw [val] at e
  exact e
#print axioms residue103
end FourthKernel.Moments.MixedRows
