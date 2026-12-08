import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue166:indexMoment 166=5590285481393:=by
  have val:weightedPopulation 23 5247414 (lowWord 5247414 166)=8177388738598:=by decide +kernel
  have e:=mixed_index_moment (r:=166) (b:=5247414) (k:=21) (h:=2) (start:=5247412) (E:=23)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper21
  rw [val] at e
  exact e
#print axioms residue166
end FourthKernel.Moments.MixedRows
