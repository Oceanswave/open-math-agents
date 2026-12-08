import RunBandRow36
import RunBandRow35
namespace FourthKernel.RunStatistics.PureRunBoundary36
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 32171534 (gainedWord RunBandRow36.word RunBandRow35.word 3240818 32171534)=169083:=by decide +kernel
theorem count52:(classStarts 52).card=5296734:=by
  have e:=adjacent_band_count (r:=51) (by decide) (by decide) (by decide) (by decide) RunBandRow36.band52 RunBandRow35.band51
  exact recover_gain e gain (by decide +kernel)
theorem count133:(classStarts 133).card=5296734:=by
  have e:=adjacent_band_count (r:=132) (by decide) (by decide) (by decide) (by decide) RunBandRow36.band133 RunBandRow35.band132
  exact recover_gain e gain (by decide +kernel)
theorem count197:(classStarts 197).card=5296734:=by
  have e:=adjacent_band_count (r:=196) (by decide) (by decide) (by decide) (by decide) RunBandRow36.band197 RunBandRow35.band196
  exact recover_gain e gain (by decide +kernel)
#print axioms count52
end FourthKernel.RunStatistics.PureRunBoundary36
