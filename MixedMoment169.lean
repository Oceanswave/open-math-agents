import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue169:indexMoment 169=577392604665:=by
  have val:weightedPopulation 24 8837459 (lowWord 8837459 169)=38472943764946:=by decide +kernel
  have e:=mixed_index_moment (r:=169) (b:=8837459) (k:=24) (h:=2) (start:=8837457) (E:=24)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper24
  rw [val] at e
  exact e
#print axioms residue169
end FourthKernel.Moments.MixedRows
