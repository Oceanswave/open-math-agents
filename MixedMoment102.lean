import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue102:indexMoment 102=5590279077168:=by
  have val:weightedPopulation 23 5247412 (lowWord 5247412 102)=8177384647998:=by decide +kernel
  have e:=mixed_index_moment (r:=102) (b:=5247412) (k:=21) (h:=0) (start:=5247412) (E:=23)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper21
  rw [val] at e
  exact e
#print axioms residue102
end FourthKernel.Moments.MixedRows
