import JointBoundary60Part0
import RunBandRow60
import RunBandRow59
namespace FourthKernel.RunStatistics.PureRunBoundary60
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 251723585 (gainedWord RunBandRow60.word RunBandRow59.word 37011975 251723585)=513759:=by
  rw [whole_pop_gains]
  rw [JointBoundary60Part0.exact_gain]

theorem count76:(classStarts 76).card=46510396:=by
  have e:=adjacent_band_count (r:=75) (by decide) (by decide) (by decide) (by decide) RunBandRow60.band76 RunBandRow59.band75
  exact recover_gain e gain (by decide +kernel)
theorem count221:(classStarts 221).card=46510396:=by
  have e:=adjacent_band_count (r:=220) (by decide) (by decide) (by decide) (by decide) RunBandRow60.band221 RunBandRow59.band220
  exact recover_gain e gain (by decide +kernel)
#print axioms count76
end FourthKernel.RunStatistics.PureRunBoundary60
