import MixedIndexMoment
namespace FourthKernel.Moments.MixedRows
open PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem residue165:indexMoment 165=3959602387777:=by
  have val:weightedPopulation 23 4550862 (lowWord 4550862 165)=6395567808314:=by decide +kernel
  have e:=mixed_index_moment (r:=165) (b:=4550862) (k:=20) (h:=2) (start:=4550860) (E:=23)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) Grow.upper20
  rw [val] at e
  exact e
#print axioms residue165
end FourthKernel.Moments.MixedRows
