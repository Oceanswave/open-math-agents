import PureCase60
import OverlappingRunBands
namespace FourthKernel.RunStatistics.RunBandRow60
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord Pure60.steps 60 320933219
theorem band76:Band 76 384017100 704950319 word:=by
  have E:=pure_band (r:=76) (k:=60) (b:=704950319) (h:=0) (K:=75) Pure60.base (by decide) Pure60.steps 320933219 Pure60.aligned Pure60.safe (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) tail60
  exact E
theorem band221:Band 221 384017102 704950321 word:=by
  have E:=pure_band (r:=221) (k:=60) (b:=704950319) (h:=2) (K:=75) Pure60.base (by decide) Pure60.steps 320933219 Pure60.aligned Pure60.safe (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) tail60
  exact E
#print axioms band76
end FourthKernel.RunStatistics.RunBandRow60
