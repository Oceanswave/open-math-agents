import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue6:indexMoment 6=2973323229790:=by
  have val:weightedPopulation 23 4550863 (lowWord 4550863 6)=7381851517163:=by decide +kernel
  have e:=mixed_index_moment (r:=6) (b:=4550863) (k:=20) (h:=3) (start:=4550860) (E:=23)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper20
  rw [val] at e
  exact e
#print axioms residue6
end FourthKernel.Moments.MixedRows
