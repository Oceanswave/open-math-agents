import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue21:indexMoment 21=2448650983111:=by
  have val:weightedPopulation 22 3819730 (lowWord 3819730 21)=4846515743474:=by decide +kernel
  have e:=mixed_index_moment (r:=21) (b:=3819730) (k:=19) (h:=3) (start:=3819727) (E:=22)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper19
  rw [val] at e
  exact e
#print axioms residue21
end FourthKernel.Moments.MixedRows
