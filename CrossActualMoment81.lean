import SplitCase81
import CrossWeight81First
import CrossWeight81Last
open private PrimeFourthUniversal.Cross.Split81.cert0 PrimeFourthUniversal.Cross.Split81.cert65 from SplitCase81
set_option maxRecDepth 45000
set_option maxHeartbeats 80000000
namespace FourthKernel.Moments.CrossFastResult
open PrimeFourthCover PrimeFourthWide PrimeFourthUniversal.Cross FourthKernel.Tail
theorem residue81:indexMoment 81=337151854250604441:=by
  have e:=cross_index_moment (r:=81) (E:=31) PrimeFourthUniversal.Cross.Split81.cert0 PrimeFourthUniversal.Cross.Split81.cert65 (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (fun q h limit => Grow.upper65 q h (by omega)) (by decide)
  have join:=cross_components_moment (k:=65) (s:=608818960) (w:=523408234) (E:=31) (F:=30) (G:=29) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) PrimeFourthUniversal.Cross.Split81.cert0
  rw [join,CrossFast81First.weighted,CrossFast81Last.weighted,PrimeFourthUniversal.Cross.Split81.lastPop.property] at e
  exact e
#print axioms residue81
end FourthKernel.Moments.CrossFastResult
