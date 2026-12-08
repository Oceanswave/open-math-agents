import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue105:indexMoment 105=577391108536:=by
  have val:weightedPopulation 24 8837457 (lowWord 8837457 105)=38472927586160:=by decide +kernel
  have e:=mixed_index_moment (r:=105) (b:=8837457) (k:=24) (h:=0) (start:=8837457) (E:=24)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper24
  rw [val] at e
  exact e
#print axioms residue105
end FourthKernel.Moments.MixedRows
