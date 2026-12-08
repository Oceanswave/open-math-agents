import JointRunSources
import RunBandRow61
import RunBandRow60
namespace FourthKernel.RunStatistics.JointBoundary61Part0
open FourthKernel.RunStatistics FourthKernel.Moments PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthWindows PrimeFourthCover PrimeFourthWide PrimeFourthBand FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 140000000
def shapes:=pairShapes 61 704950319
theorem cert:compatible 75 Compact.base 1 inputs shapes=true ∧ validChain [(320933219,0)] shapes=true:=by decide +kernel
theorem value:ones 281954253 (pairGain shapes 61 422996066 384017100 422996066 281954253)=527722:=by decide +kernel
theorem exact_gain:populationAt (gainedWord RunBandRow61.word RunBandRow60.word 38978966 281954253) 0 281954253=527722:=by
  have cur:SourceWord Pure61.steps 61 422996066 357542281:=given_source (K:=75) (base:=Pure61.base) (by decide) Pure61.aligned Pure61.safe (by decide) (by decide +kernel) (by decide +kernel)
  have cur2:SourceWord shapes 61 422996066 281954253:=given_source (K:=75) (base:=Compact.base) (by decide) cert.1 cert.2 (by decide) (by decide +kernel) (by decide +kernel)
  have prev:SourceWord Pure60.steps 60 384017100 320933219:=given_source (K:=75) (base:=Pure60.base) (by decide) Pure60.aligned Pure60.safe (by decide) (by decide +kernel) (by decide +kernel)
  have prev2:SourceWord shapes 60 384017100 320933219:=given_source (K:=75) (base:=Compact.base) (by decide) cert.1 cert.2 (by decide) (by decide +kernel) (by decide +kernel)
  exact (joint_slice (start:=422996066) cur prev cur2 prev2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans value
#print axioms exact_gain
end FourthKernel.RunStatistics.JointBoundary61Part0
