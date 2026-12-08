import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue168:indexMoment 168=3477344558510:=by
  have val:weightedPopulation 23 7595738 (lowWord 7595738 168)=25370269525943:=by decide +kernel
  have e:=mixed_index_moment (r:=168) (b:=7595738) (k:=23) (h:=2) (start:=7595736) (E:=23)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper23
  rw [val] at e
  exact e
#print axioms residue168
end FourthKernel.Moments.MixedRows
