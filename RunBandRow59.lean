import PureCase59
import OverlappingRunBands
namespace FourthKernel.RunStatistics.RunBandRow59
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord Pure59.steps 59 288735560
theorem band75:Band 75 347005125 635740685 word:=by
  have E:=pure_band (r:=75) (k:=59) (b:=635740685) (h:=0) (K:=75) Pure59.base (by decide) Pure59.steps 288735560 Pure59.aligned Pure59.safe (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) tail59
  exact E
theorem band220:Band 220 347005127 635740687 word:=by
  have E:=pure_band (r:=220) (k:=59) (b:=635740685) (h:=2) (K:=75) Pure59.base (by decide) Pure59.steps 288735560 Pure59.aligned Pure59.safe (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) tail59
  exact E
#print axioms band75
end FourthKernel.RunStatistics.RunBandRow59
