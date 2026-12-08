import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue8:indexMoment 8=421907689191:=by
  have val:weightedPopulation 23 6470465 (lowWord 6470465 8)=20511547733689:=by decide +kernel
  have e:=mixed_index_moment (r:=8) (b:=6470465) (k:=22) (h:=3) (start:=6470462) (E:=23)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper22
  rw [val] at e
  exact e
#print axioms residue8
end FourthKernel.Moments.MixedRows
