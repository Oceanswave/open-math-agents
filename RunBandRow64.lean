import PureCase64
import OverlappingRunBands
namespace FourthKernel.RunStatistics.RunBandRow64
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord Pure64.steps 64 481741037
theorem band80:Band 80 555077636 1036818673 word:=by
  have E:=pure_band (r:=80) (k:=64) (b:=1036818673) (h:=0) (K:=75) Pure64.base (by decide) Pure64.steps 481741037 Pure64.aligned Pure64.safe (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) tail64
  exact E
theorem band225:Band 225 555077638 1036818675 word:=by
  have E:=pure_band (r:=225) (k:=64) (b:=1036818673) (h:=2) (K:=75) Pure64.base (by decide) Pure64.steps 481741037 Pure64.aligned Pure64.safe (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) tail64
  exact E
#print axioms band80
end FourthKernel.RunStatistics.RunBandRow64
