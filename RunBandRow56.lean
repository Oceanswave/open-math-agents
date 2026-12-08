import PureCase56
import OverlappingRunBands
namespace FourthKernel.RunStatistics.RunBandRow56
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord Pure56.steps 56 185226912
theorem band72:Band 72 263592049 448818961 word:=by
  have E:=pure_band (r:=72) (k:=56) (b:=448818961) (h:=0) (K:=75) Pure56.base (by decide) Pure56.steps 185226912 Pure56.aligned Pure56.safe (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) tail56
  exact E
theorem band217:Band 217 263592051 448818963 word:=by
  have E:=pure_band (r:=217) (k:=56) (b:=448818961) (h:=2) (K:=75) Pure56.base (by decide) Pure56.steps 185226912 Pure56.aligned Pure56.safe (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) tail56
  exact E
#print axioms band72
end FourthKernel.RunStatistics.RunBandRow56
