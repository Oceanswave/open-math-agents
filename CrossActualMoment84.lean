import RecoverCrossIndex
import MirrorCase84
import CrossWeight84First
import CrossWeight84Last
open private PrimeFourthUniversal.Cross.Mirror84.cert3 PrimeFourthUniversal.Cross.Mirror84.cert68 from MirrorCase84
set_option maxRecDepth 45000
set_option maxHeartbeats 80000000
namespace FourthKernel.Moments.CrossFastResult
open PrimeFourthCover PrimeFourthWide PrimeFourthUniversal.Cross FourthKernel.Tail
theorem residue84:indexMoment 84=547331904289652069:=by
  apply recover_cross_index (j:=3) (k:=68) (b:=1212276240) (s:=795740684) (w:=416535556) (E:=31) (F:=30) (G:=29) (low:=69254796787055) (pop:=166420897) (high:=54977802931018008)
  · exact cross_index_moment (r:=84) (E:=31) PrimeFourthUniversal.Cross.Mirror84.cert3 PrimeFourthUniversal.Cross.Mirror84.cert68 (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (fun q h limit => PrimeFourthCover.Mirror.upper68 q h (by omega)) (by decide)
  · exact cross_components_moment (k:=68) (s:=795740684) (w:=416535556) (E:=31) (F:=30) (G:=29) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) PrimeFourthUniversal.Cross.Mirror84.cert3
  · exact CrossFast84First.weighted
  · exact PrimeFourthUniversal.Cross.Mirror84.lastPop.property
  · exact CrossFast84Last.weighted
  · decide +kernel
#print axioms residue84
end FourthKernel.Moments.CrossFastResult
