import PureCase57
import OverlappingRunBands
namespace FourthKernel.RunStatistics.RunBandRow57
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord Pure57.steps 57 219658111
theorem band73:Band 73 289570547 509228658 word:=by
  have E:=pure_band (r:=73) (k:=57) (b:=509228658) (h:=0) (K:=75) Pure57.base (by decide) Pure57.steps 219658111 Pure57.aligned Pure57.safe (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) tail57
  exact E
theorem band218:Band 218 289570549 509228660 word:=by
  have E:=pure_band (r:=218) (k:=57) (b:=509228658) (h:=2) (K:=75) Pure57.base (by decide) Pure57.steps 219658111 Pure57.aligned Pure57.safe (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) tail57
  exact E
#print axioms band73
end FourthKernel.RunStatistics.RunBandRow57
