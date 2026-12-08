import PureCase53
import OverlappingRunBands
namespace FourthKernel.RunStatistics.RunBandRow53
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord Pure53.steps 53 196224994
theorem band69:Band 69 194771073 390996067 word:=by
  have E:=pure_band (r:=69) (k:=53) (b:=390996067) (h:=0) (K:=75) Pure53.base (by decide) Pure53.steps 196224994 Pure53.aligned Pure53.safe (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) tail53
  exact E
theorem band214:Band 214 194771075 390996069 word:=by
  have E:=pure_band (r:=214) (k:=53) (b:=390996067) (h:=2) (K:=75) Pure53.base (by decide) Pure53.steps 196224994 Pure53.aligned Pure53.safe (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) tail53
  exact E
#print axioms band69
end FourthKernel.RunStatistics.RunBandRow53
