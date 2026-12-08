import RunBandRow51
import RunBandRow50
namespace FourthKernel.RunStatistics.PureRunBoundary51
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 127637262 (gainedWord RunBandRow51.word RunBandRow50.word 16538025 127637262)=328111:=by decide +kernel
theorem count67:(classStarts 67).card=22031256:=by
  have e:=adjacent_band_count (r:=66) (by decide) (by decide) (by decide) (by decide) RunBandRow51.band67 RunBandRow50.band66
  exact recover_gain e gain (by decide +kernel)
theorem count212:(classStarts 212).card=22031256:=by
  have e:=adjacent_band_count (r:=211) (by decide) (by decide) (by decide) (by decide) RunBandRow51.band212 RunBandRow50.band211
  exact recover_gain e gain (by decide +kernel)
#print axioms count67
end FourthKernel.RunStatistics.PureRunBoundary51
