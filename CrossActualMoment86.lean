import RecoverCrossIndex
import ChoppedCase86
import CrossWeight86First
import CrossWeight86Last
open private PrimeFourthUniversal.Cross.Split86.cert5 PrimeFourthUniversal.Cross.Split86.cert70 from ChoppedCase86
set_option maxRecDepth 45000
set_option maxHeartbeats 80000000
namespace FourthKernel.Moments.CrossFastResult
open PrimeFourthCover PrimeFourthWide PrimeFourthUniversal.Cross FourthKernel.Tail
theorem residue86:indexMoment 86=653858483678902056:=by
  apply recover_cross_index (j:=5) (k:=70) (b:=1417710524) (s:=940538346) (w:=477172178) (E:=31) (F:=30) (G:=29) (low:=54349067398182063) (pop:=231751018) (high:=78773293990701679)
  · exact cross_index_moment (r:=86) (E:=31) PrimeFourthUniversal.Cross.Split86.cert5 PrimeFourthUniversal.Cross.Split86.cert70 (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (fun q h limit => by omega) (by decide)
  · exact cross_components_moment (k:=70) (s:=940538346) (w:=477172178) (E:=31) (F:=30) (G:=29) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) PrimeFourthUniversal.Cross.Split86.cert5
  · exact CrossFast86First.weighted
  · exact PrimeFourthUniversal.Cross.Split86.lastPop.property
  · exact CrossFast86Last.weighted
  · decide +kernel
#print axioms residue86
end FourthKernel.Moments.CrossFastResult
