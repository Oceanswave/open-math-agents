import SplitCase83
import CrossWeight83First
import CrossWeight83Last
open private PrimeFourthUniversal.Cross.Split83.cert2 PrimeFourthUniversal.Cross.Split83.cert67 from SplitCase83
set_option maxRecDepth 45000
set_option maxHeartbeats 80000000
namespace FourthKernel.Moments.CrossFastResult
open PrimeFourthCover PrimeFourthWide PrimeFourthUniversal.Cross FourthKernel.Tail
theorem residue83:indexMoment 83=466914815756110718:=by
  have e:=cross_index_moment (r:=83) (E:=31) PrimeFourthUniversal.Cross.Split83.cert2 PrimeFourthUniversal.Cross.Split83.cert67 (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (fun q h limit => Grow.upper67 q h (by omega)) (by decide)
  have join:=cross_components_moment (k:=67) (s:=731043172) (w:=612423849) (E:=31) (F:=30) (G:=30) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) PrimeFourthUniversal.Cross.Split83.cert2
  rw [join,CrossFast83First.weighted,CrossFast83Last.weighted,PrimeFourthUniversal.Cross.Split83.lastPop.property] at e
  exact e
#print axioms residue83
end FourthKernel.Moments.CrossFastResult
