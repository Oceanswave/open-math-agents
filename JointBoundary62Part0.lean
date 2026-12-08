import JointRunSources
import RunBandRow62
import RunBandRow61
namespace FourthKernel.RunStatistics.JointBoundary62Part0
open FourthKernel.RunStatistics FourthKernel.Moments PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthWindows PrimeFourthCover PrimeFourthWide PrimeFourthBand FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 140000000
def shapes:=pairShapes 62 780538347
theorem cert:compatible 75 Compact.base 1 inputs shapes=true ∧ validChain [(357542281,0)] shapes=true:=by decide +kernel
theorem value:ones 317550927 (pairGain shapes 62 462987420 422996066 462987420 317550927)=540880:=by decide +kernel
theorem exact_gain:populationAt (gainedWord RunBandRow62.word RunBandRow61.word 39991354 317550927) 0 317550927=540880:=by
  have cur:SourceWord Pure62.steps 62 462987420 398204588:=given_source (K:=75) (base:=Pure62.base) (by decide) Pure62.aligned Pure62.safe (by decide) (by decide +kernel) (by decide +kernel)
  have cur2:SourceWord shapes 62 462987420 317550927:=given_source (K:=75) (base:=Compact.base) (by decide) cert.1 cert.2 (by decide) (by decide +kernel) (by decide +kernel)
  have prev:SourceWord Pure61.steps 61 422996066 357542281:=given_source (K:=75) (base:=Pure61.base) (by decide) Pure61.aligned Pure61.safe (by decide) (by decide +kernel) (by decide +kernel)
  have prev2:SourceWord shapes 61 422996066 357542281:=given_source (K:=75) (base:=Compact.base) (by decide) cert.1 cert.2 (by decide) (by decide +kernel) (by decide +kernel)
  exact (joint_slice (start:=462987420) cur prev cur2 prev2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans value
#print axioms exact_gain
end FourthKernel.RunStatistics.JointBoundary62Part0
