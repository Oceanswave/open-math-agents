import PureCase58
import OverlappingRunBands
namespace FourthKernel.RunStatistics.RunBandRow58
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord Pure58.steps 58 254746593
theorem band74:Band 74 316296580 571043173 word:=by
  have E:=pure_band (r:=74) (k:=58) (b:=571043173) (h:=0) (K:=75) Pure58.base (by decide) Pure58.steps 254746593 Pure58.aligned Pure58.safe (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) tail58
  exact E
theorem band219:Band 219 316296582 571043175 word:=by
  have E:=pure_band (r:=219) (k:=58) (b:=571043173) (h:=2) (K:=75) Pure58.base (by decide) Pure58.steps 254746593 Pure58.aligned Pure58.safe (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) tail58
  exact E
#print axioms band74
end FourthKernel.RunStatistics.RunBandRow58
