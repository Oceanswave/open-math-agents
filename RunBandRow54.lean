import PureCase54
import OverlappingRunBands
namespace FourthKernel.RunStatistics.RunBandRow54
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord Pure54.steps 54 214399205
theorem band70:Band 70 216588216 430987421 word:=by
  have E:=pure_band (r:=70) (k:=54) (b:=430987421) (h:=0) (K:=75) Pure54.base (by decide) Pure54.steps 214399205 Pure54.aligned Pure54.safe (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) tail54
  exact E
theorem band215:Band 215 216588218 430987423 word:=by
  have E:=pure_band (r:=215) (k:=54) (b:=430987421) (h:=2) (K:=75) Pure54.base (by decide) Pure54.steps 214399205 Pure54.aligned Pure54.safe (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) tail54
  exact E
#print axioms band70
end FourthKernel.RunStatistics.RunBandRow54
