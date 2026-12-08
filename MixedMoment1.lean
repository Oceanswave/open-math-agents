import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue1:indexMoment 1=546757384506:=by
  have val:weightedPopulation 21 2020441 (lowWord 2020441 1)=1494332522514:=by decide +kernel
  have e:=mixed_index_moment (r:=1) (b:=2020441) (k:=15) (h:=3) (start:=2020438) (E:=21)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper15
  rw [val] at e
  exact e
#print axioms residue1
end FourthKernel.Moments.MixedRows
