import JointRunSources
import RunBandRow64
import RunBandRow63
namespace FourthKernel.RunStatistics.JointBoundary64Part0
open FourthKernel.RunStatistics FourthKernel.Moments PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthWindows PrimeFourthCover PrimeFourthWide PrimeFourthBand FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 140000000
def shapes:=pairShapes 64 947161745
theorem cert:compatible 75 Compact.base 1 inputs shapes=true ∧ validChain [(442099162,0)] shapes=true:=by decide +kernel
theorem value:ones 392084109 (pairGain shapes 64 555077636 505062583 555077636 392084109)=571702:=by decide +kernel
theorem exact_gain:populationAt (gainedWord RunBandRow64.word RunBandRow63.word 50015053 392084109) 0 392084109=571702:=by
  have cur:SourceWord Pure64.steps 64 555077636 481741037:=given_source (K:=75) (base:=Pure64.base) (by decide) Pure64.aligned Pure64.safe (by decide) (by decide +kernel) (by decide +kernel)
  have cur2:SourceWord shapes 64 555077636 392084109:=given_source (K:=75) (base:=Compact.base) (by decide) cert.1 cert.2 (by decide) (by decide +kernel) (by decide +kernel)
  have prev:SourceWord Pure63.steps 63 505062583 442099162:=given_source (K:=75) (base:=Pure63.base) (by decide) Pure63.aligned Pure63.safe (by decide) (by decide +kernel) (by decide +kernel)
  have prev2:SourceWord shapes 63 505062583 442099162:=given_source (K:=75) (base:=Compact.base) (by decide) cert.1 cert.2 (by decide) (by decide +kernel) (by decide +kernel)
  exact (joint_slice (start:=555077636) cur prev cur2 prev2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans value
#print axioms exact_gain
end FourthKernel.RunStatistics.JointBoundary64Part0
