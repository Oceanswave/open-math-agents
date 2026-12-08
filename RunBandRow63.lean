import PureCase63
import OverlappingRunBands
namespace FourthKernel.RunStatistics.RunBandRow63
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord Pure63.steps 63 442099162
theorem band79:Band 79 505062583 947161745 word:=by
  have E:=pure_band (r:=79) (k:=63) (b:=947161745) (h:=0) (K:=75) Pure63.base (by decide) Pure63.steps 442099162 Pure63.aligned Pure63.safe (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) tail63
  exact E
theorem band224:Band 224 505062585 947161747 word:=by
  have E:=pure_band (r:=224) (k:=63) (b:=947161745) (h:=2) (K:=75) Pure63.base (by decide) Pure63.steps 442099162 Pure63.aligned Pure63.safe (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) tail63
  exact E
#print axioms band79
end FourthKernel.RunStatistics.RunBandRow63
