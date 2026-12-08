import RunBandRow37
import RunBandRow36
namespace FourthKernel.RunStatistics.PureRunBoundary37
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 38743319 (gainedWord RunBandRow37.word RunBandRow36.word 3732271 38743319)=183103:=by decide +kernel
theorem count53:(classStarts 53).card=5958365:=by
  have e:=adjacent_band_count (r:=52) (by decide) (by decide) (by decide) (by decide) RunBandRow37.band53 RunBandRow36.band52
  exact recover_gain e gain (by decide +kernel)
theorem count134:(classStarts 134).card=5958365:=by
  have e:=adjacent_band_count (r:=133) (by decide) (by decide) (by decide) (by decide) RunBandRow37.band134 RunBandRow36.band133
  exact recover_gain e gain (by decide +kernel)
theorem count198:(classStarts 198).card=5958365:=by
  have e:=adjacent_band_count (r:=197) (by decide) (by decide) (by decide) (by decide) RunBandRow37.band198 RunBandRow36.band197
  exact recover_gain e gain (by decide +kernel)
#print axioms count53
end FourthKernel.RunStatistics.PureRunBoundary37
