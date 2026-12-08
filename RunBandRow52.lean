import PureCase52
import OverlappingRunBands
namespace FourthKernel.RunStatistics.RunBandRow52
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord Pure52.steps 52 177180822
theorem band68:Band 68 174836279 352017101 word:=by
  have E:=pure_band (r:=68) (k:=52) (b:=352017101) (h:=0) (K:=75) Pure52.base (by decide) Pure52.steps 177180822 Pure52.aligned Pure52.safe (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) tail52
  exact E
theorem band213:Band 213 174836281 352017103 word:=by
  have E:=pure_band (r:=213) (k:=52) (b:=352017101) (h:=2) (K:=75) Pure52.base (by decide) Pure52.steps 177180822 Pure52.aligned Pure52.safe (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) tail52
  exact E
#print axioms band68
end FourthKernel.RunStatistics.RunBandRow52
