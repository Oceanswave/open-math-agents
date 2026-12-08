import SplitCase82
import CrossWeight82First
import CrossWeight82Last
open private PrimeFourthUniversal.Cross.Split82.cert1 PrimeFourthUniversal.Cross.Split82.cert66 from SplitCase82
set_option maxRecDepth 45000
set_option maxHeartbeats 80000000
namespace FourthKernel.Moments.CrossFastResult
open PrimeFourthCover PrimeFourthWide PrimeFourthUniversal.Cross FourthKernel.Tail
theorem residue82:indexMoment 82=397256585534204588:=by
  have e:=cross_index_moment (r:=82) (E:=31) PrimeFourthUniversal.Cross.Split82.cert1 PrimeFourthUniversal.Cross.Split82.cert66 (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (fun q h limit => Grow.upper66 q h (by omega)) (by decide)
  have join:=cross_components_moment (k:=66) (s:=669228657) (w:=566501024) (E:=31) (F:=30) (G:=30) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) PrimeFourthUniversal.Cross.Split82.cert1
  rw [join,CrossFast82First.weighted,CrossFast82Last.weighted,PrimeFourthUniversal.Cross.Split82.lastPop.property] at e
  exact e
#print axioms residue82
end FourthKernel.Moments.CrossFastResult
