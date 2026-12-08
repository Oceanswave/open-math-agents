import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue22:indexMoment 22=2969005488620:=by
  have val:weightedPopulation 23 4550863 (lowWord 4550863 22)=7386169258333:=by decide +kernel
  have e:=mixed_index_moment (r:=22) (b:=4550863) (k:=20) (h:=3) (start:=4550860) (E:=23)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper20
  rw [val] at e
  exact e
#print axioms residue22
end FourthKernel.Moments.MixedRows
