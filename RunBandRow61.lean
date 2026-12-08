import PureCase61
import OverlappingRunBands
namespace FourthKernel.RunStatistics.RunBandRow61
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord Pure61.steps 61 357542281
theorem band77:Band 77 422996066 780538347 word:=by
  have E:=pure_band (r:=77) (k:=61) (b:=780538347) (h:=0) (K:=75) Pure61.base (by decide) Pure61.steps 357542281 Pure61.aligned Pure61.safe (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) tail61
  exact E
theorem band222:Band 222 422996068 780538349 word:=by
  have E:=pure_band (r:=222) (k:=61) (b:=780538347) (h:=2) (K:=75) Pure61.base (by decide) Pure61.steps 357542281 Pure61.aligned Pure61.safe (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) tail61
  exact E
#print axioms band77
end FourthKernel.RunStatistics.RunBandRow61
