import RunBandRow44
import RunBandRow43
namespace FourthKernel.RunStatistics.PureRunBoundary44
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 94766828 (gainedWord RunBandRow44.word RunBandRow43.word 8258831 94766828)=248255:=by decide +kernel
theorem count60:(classStarts 60).card=12018305:=by
  have e:=adjacent_band_count (r:=59) (by decide) (by decide) (by decide) (by decide) RunBandRow44.band60 RunBandRow43.band59
  exact recover_gain e gain (by decide +kernel)
theorem count141:(classStarts 141).card=12018305:=by
  have e:=adjacent_band_count (r:=140) (by decide) (by decide) (by decide) (by decide) RunBandRow44.band141 RunBandRow43.band140
  exact recover_gain e gain (by decide +kernel)
theorem count205:(classStarts 205).card=12018305:=by
  have e:=adjacent_band_count (r:=204) (by decide) (by decide) (by decide) (by decide) RunBandRow44.band205 RunBandRow43.band204
  exact recover_gain e gain (by decide +kernel)
#print axioms count60
end FourthKernel.RunStatistics.PureRunBoundary44
