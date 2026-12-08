import RunBandRow43
import RunBandRow42
namespace FourthKernel.RunStatistics.PureRunBoundary43
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 84848699 (gainedWord RunBandRow43.word RunBandRow42.word 6534330 84848699)=239079:=by decide +kernel
theorem count59:(classStarts 59).card=10957570:=by
  have e:=adjacent_band_count (r:=58) (by decide) (by decide) (by decide) (by decide) RunBandRow43.band59 RunBandRow42.band58
  exact recover_gain e gain (by decide +kernel)
theorem count140:(classStarts 140).card=10957570:=by
  have e:=adjacent_band_count (r:=139) (by decide) (by decide) (by decide) (by decide) RunBandRow43.band140 RunBandRow42.band139
  exact recover_gain e gain (by decide +kernel)
theorem count204:(classStarts 204).card=10957570:=by
  have e:=adjacent_band_count (r:=203) (by decide) (by decide) (by decide) (by decide) RunBandRow43.band204 RunBandRow42.band203
  exact recover_gain e gain (by decide +kernel)
#print axioms count59
end FourthKernel.RunStatistics.PureRunBoundary43
