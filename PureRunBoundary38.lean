import RunBandRow38
import RunBandRow37
namespace FourthKernel.RunStatistics.PureRunBoundary38
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 45529203 (gainedWord RunBandRow38.word RunBandRow37.word 4277607 45529203)=195667:=by decide +kernel
theorem count54:(classStarts 54).card=6657320:=by
  have e:=adjacent_band_count (r:=53) (by decide) (by decide) (by decide) (by decide) RunBandRow38.band54 RunBandRow37.band53
  exact recover_gain e gain (by decide +kernel)
theorem count135:(classStarts 135).card=6657320:=by
  have e:=adjacent_band_count (r:=134) (by decide) (by decide) (by decide) (by decide) RunBandRow38.band135 RunBandRow37.band134
  exact recover_gain e gain (by decide +kernel)
theorem count199:(classStarts 199).card=6657320:=by
  have e:=adjacent_band_count (r:=198) (by decide) (by decide) (by decide) (by decide) RunBandRow38.band199 RunBandRow37.band198
  exact recover_gain e gain (by decide +kernel)
#print axioms count54
end FourthKernel.RunStatistics.PureRunBoundary38
