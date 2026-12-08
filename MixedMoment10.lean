import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue10:indexMoment 10=77801601643:=by
  have val:weightedPopulation 21 2094317 (lowWord 2094317 10)=2115279199443:=by decide +kernel
  have e:=mixed_index_moment (r:=10) (b:=2094317) (k:=10) (h:=0) (start:=2094317) (E:=21)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper10
  rw [val] at e
  exact e
#print axioms residue10
end FourthKernel.Moments.MixedRows
