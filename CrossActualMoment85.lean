import RecoverCrossIndex
import MirrorCase85
import CrossWeight85First
import CrossWeight85Last
open private PrimeFourthUniversal.Cross.Mirror85.cert4 PrimeFourthUniversal.Cross.Mirror85.cert69 from MirrorCase85
set_option maxRecDepth 45000
set_option maxHeartbeats 80000000
namespace FourthKernel.Moments.CrossFastResult
open PrimeFourthCover PrimeFourthWide PrimeFourthUniversal.Cross FourthKernel.Tail
theorem residue85:indexMoment 85=636461602952379273:=by
  apply recover_cross_index (j:=4) (k:=69) (b:=1307673851) (s:=864950318) (w:=442723533) (E:=31) (F:=30) (G:=29) (low:=2315156987065009) (pop:=178045507) (high:=62228171803182667)
  · exact cross_index_moment (r:=85) (E:=31) PrimeFourthUniversal.Cross.Mirror85.cert4 PrimeFourthUniversal.Cross.Mirror85.cert69 (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (fun q h limit => PrimeFourthCover.Mirror.upper69 q h (by omega)) (by decide)
  · exact cross_components_moment (k:=69) (s:=864950318) (w:=442723533) (E:=31) (F:=30) (G:=29) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) PrimeFourthUniversal.Cross.Mirror85.cert4
  · exact CrossFast85First.weighted
  · exact PrimeFourthUniversal.Cross.Mirror85.lastPop.property
  · exact CrossFast85Last.weighted
  · decide +kernel
#print axioms residue85
end FourthKernel.Moments.CrossFastResult
