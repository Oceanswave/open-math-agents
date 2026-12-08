import PureCase62
import OverlappingRunBands
namespace FourthKernel.RunStatistics.RunBandRow62
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord Pure62.steps 62 398204588
theorem band78:Band 78 462987420 861192008 word:=by
  have E:=pure_band (r:=78) (k:=62) (b:=861192008) (h:=0) (K:=75) Pure62.base (by decide) Pure62.steps 398204588 Pure62.aligned Pure62.safe (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) tail62
  exact E
theorem band223:Band 223 462987422 861192010 word:=by
  have E:=pure_band (r:=223) (k:=62) (b:=861192008) (h:=2) (K:=75) Pure62.base (by decide) Pure62.steps 398204588 Pure62.aligned Pure62.safe (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) tail62
  exact E
#print axioms band78
end FourthKernel.RunStatistics.RunBandRow62
