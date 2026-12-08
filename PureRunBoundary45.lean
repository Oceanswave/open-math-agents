import RunBandRow45
import RunBandRow44
import PaddedRunBands
namespace FourthKernel.RunStatistics.PureRunBoundary45
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 104397566 (gainedWord (padWord RunBandRow45.word 85103126 19294440) RunBandRow44.word 10304056 104397566)=256297:=by decide +kernel
theorem count61:(classStarts 61).card=13147463:=by
  have e:=adjacent_band_count (r:=60) (by decide) (by decide) (by decide) (by decide) (raise_band (e:=182065514) (by decide) (by decide) RunBandRow45.band61) RunBandRow44.band60
  exact recover_gain e gain (by decide +kernel)
theorem count142:(classStarts 142).card=13147463:=by
  have e:=adjacent_band_count (r:=141) (by decide) (by decide) (by decide) (by decide) (raise_band (e:=182065514) (by decide) (by decide) RunBandRow45.band142) RunBandRow44.band141
  exact recover_gain e gain (by decide +kernel)
theorem count206:(classStarts 206).card=13147463:=by
  have e:=adjacent_band_count (r:=205) (by decide) (by decide) (by decide) (by decide) (raise_band (e:=182065516) (by decide) (by decide) RunBandRow45.band206) RunBandRow44.band205
  exact recover_gain e gain (by decide +kernel)
#print axioms count61
end FourthKernel.RunStatistics.PureRunBoundary45
