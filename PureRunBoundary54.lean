import RunBandRow54
import RunBandRow53
namespace FourthKernel.RunStatistics.PureRunBoundary54
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 174407851 (gainedWord RunBandRow54.word RunBandRow53.word 21817143 174407851)=395171:=by decide +kernel
theorem count70:(classStarts 70).card=28628549:=by
  have e:=adjacent_band_count (r:=69) (by decide) (by decide) (by decide) (by decide) RunBandRow54.band70 RunBandRow53.band69
  exact recover_gain e gain (by decide +kernel)
theorem count215:(classStarts 215).card=28628549:=by
  have e:=adjacent_band_count (r:=214) (by decide) (by decide) (by decide) (by decide) RunBandRow54.band215 RunBandRow53.band214
  exact recover_gain e gain (by decide +kernel)
#print axioms count70
end FourthKernel.RunStatistics.PureRunBoundary54
