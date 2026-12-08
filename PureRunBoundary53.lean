import RunBandRow53
import RunBandRow52
namespace FourthKernel.RunStatistics.PureRunBoundary53
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 157246028 (gainedWord RunBandRow53.word RunBandRow52.word 19934794 157246028)=372702:=by decide +kernel
theorem count69:(classStarts 69).card=26243370:=by
  have e:=adjacent_band_count (r:=68) (by decide) (by decide) (by decide) (by decide) RunBandRow53.band69 RunBandRow52.band68
  exact recover_gain e gain (by decide +kernel)
theorem count214:(classStarts 214).card=26243370:=by
  have e:=adjacent_band_count (r:=213) (by decide) (by decide) (by decide) (by decide) RunBandRow53.band214 RunBandRow52.band213
  exact recover_gain e gain (by decide +kernel)
#print axioms count69
end FourthKernel.RunStatistics.PureRunBoundary53
