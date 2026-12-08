import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue9:indexMoment 9=113804259050:=by
  have val:weightedPopulation 23 7595739 (lowWord 7595739 9)=28733817421141:=by decide +kernel
  have e:=mixed_index_moment (r:=9) (b:=7595739) (k:=23) (h:=3) (start:=7595736) (E:=23)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper23
  rw [val] at e
  exact e
#print axioms residue9
end FourthKernel.Moments.MixedRows
