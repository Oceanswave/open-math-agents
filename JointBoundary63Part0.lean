import JointRunSources
import RunBandRow63
import RunBandRow62
namespace FourthKernel.RunStatistics.JointBoundary63Part0
open FourthKernel.RunStatistics FourthKernel.Moments PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthWindows PrimeFourthCover PrimeFourthWide PrimeFourthBand FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 140000000
def shapes:=pairShapes 63 861192008
theorem cert:compatible 75 Compact.base 1 inputs shapes=true ∧ validChain [(398204588,0)] shapes=true:=by decide +kernel
theorem value:ones 356129425 (pairGain shapes 63 505062583 462987420 505062583 356129425)=556065:=by decide +kernel
theorem exact_gain:populationAt (gainedWord RunBandRow63.word RunBandRow62.word 42075163 356129425) 0 356129425=556065:=by
  have cur:SourceWord Pure63.steps 63 505062583 442099162:=given_source (K:=75) (base:=Pure63.base) (by decide) Pure63.aligned Pure63.safe (by decide) (by decide +kernel) (by decide +kernel)
  have cur2:SourceWord shapes 63 505062583 356129425:=given_source (K:=75) (base:=Compact.base) (by decide) cert.1 cert.2 (by decide) (by decide +kernel) (by decide +kernel)
  have prev:SourceWord Pure62.steps 62 462987420 398204588:=given_source (K:=75) (base:=Pure62.base) (by decide) Pure62.aligned Pure62.safe (by decide) (by decide +kernel) (by decide +kernel)
  have prev2:SourceWord shapes 62 462987420 398204588:=given_source (K:=75) (base:=Compact.base) (by decide) cert.1 cert.2 (by decide) (by decide +kernel) (by decide +kernel)
  exact (joint_slice (start:=505062583) cur prev cur2 prev2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans value
#print axioms exact_gain
end FourthKernel.RunStatistics.JointBoundary63Part0
