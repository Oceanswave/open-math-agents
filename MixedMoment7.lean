import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue7:indexMoment 7=1969381653999:=by
  have val:weightedPopulation 23 5247415 (lowWord 5247415 7)=11798297813406:=by decide +kernel
  have e:=mixed_index_moment (r:=7) (b:=5247415) (k:=21) (h:=3) (start:=5247412) (E:=23)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper21
  rw [val] at e
  exact e
#print axioms residue7
end FourthKernel.Moments.MixedRows
