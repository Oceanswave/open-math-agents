import JointRunSources
import RunBandRow60
import RunBandRow59
namespace FourthKernel.RunStatistics.JointBoundary60Part0
open FourthKernel.RunStatistics FourthKernel.Moments PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthWindows PrimeFourthCover PrimeFourthWide PrimeFourthBand FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 140000000
def shapes:=pairShapes 60 635740685
theorem cert:compatible 75 Compact.base 1 inputs shapes=true ∧ validChain [(288735560,0)] shapes=true:=by decide +kernel
theorem value:ones 251723585 (pairGain shapes 60 384017100 347005125 384017100 251723585)=513759:=by decide +kernel
theorem exact_gain:populationAt (gainedWord RunBandRow60.word RunBandRow59.word 37011975 251723585) 0 251723585=513759:=by
  have cur:SourceWord Pure60.steps 60 384017100 320933219:=given_source (K:=75) (base:=Pure60.base) (by decide) Pure60.aligned Pure60.safe (by decide) (by decide +kernel) (by decide +kernel)
  have cur2:SourceWord shapes 60 384017100 251723585:=given_source (K:=75) (base:=Compact.base) (by decide) cert.1 cert.2 (by decide) (by decide +kernel) (by decide +kernel)
  have prev:SourceWord Pure59.steps 59 347005125 288735560:=given_source (K:=75) (base:=Pure59.base) (by decide) Pure59.aligned Pure59.safe (by decide) (by decide +kernel) (by decide +kernel)
  have prev2:SourceWord shapes 59 347005125 288735560:=given_source (K:=75) (base:=Compact.base) (by decide) cert.1 cert.2 (by decide) (by decide +kernel) (by decide +kernel)
  exact (joint_slice (start:=384017100) cur prev cur2 prev2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans value
#print axioms exact_gain
end FourthKernel.RunStatistics.JointBoundary60Part0
