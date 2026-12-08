import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue17:indexMoment 17=522720801731:=by
  have val:weightedPopulation 21 2020441 (lowWord 2020441 17)=1518369105289:=by decide +kernel
  have e:=mixed_index_moment (r:=17) (b:=2020441) (k:=15) (h:=3) (start:=2020438) (E:=21)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper15
  rw [val] at e
  exact e
#print axioms residue17
end FourthKernel.Moments.MixedRows
