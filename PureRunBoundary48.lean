import RunBandRow48
import RunBandRow47
namespace FourthKernel.RunStatistics.PureRunBoundary48
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 94591055 (gainedWord RunBandRow48.word RunBandRow47.word 12280398 94591055)=282073:=by decide +kernel
theorem count64:(classStarts 64).card=17007760:=by
  have e:=adjacent_band_count (r:=63) (by decide) (by decide) (by decide) (by decide) RunBandRow48.band64 RunBandRow47.band63
  exact recover_gain e gain (by decide +kernel)
theorem count209:(classStarts 209).card=17007760:=by
  have e:=adjacent_band_count (r:=208) (by decide) (by decide) (by decide) (by decide) RunBandRow48.band209 RunBandRow47.band208
  exact recover_gain e gain (by decide +kernel)
#print axioms count64
end FourthKernel.RunStatistics.PureRunBoundary48
