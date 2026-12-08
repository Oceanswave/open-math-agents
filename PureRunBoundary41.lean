import RunBandRow41
import RunBandRow40
namespace FourthKernel.RunStatistics.PureRunBoundary41
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 67064737 (gainedWord RunBandRow41.word RunBandRow40.word 5781200 67064737)=221090:=by decide +kernel
theorem count57:(classStarts 57).card=9053451:=by
  have e:=adjacent_band_count (r:=56) (by decide) (by decide) (by decide) (by decide) RunBandRow41.band57 RunBandRow40.band56
  exact recover_gain e gain (by decide +kernel)
theorem count138:(classStarts 138).card=9053451:=by
  have e:=adjacent_band_count (r:=137) (by decide) (by decide) (by decide) (by decide) RunBandRow41.band138 RunBandRow40.band137
  exact recover_gain e gain (by decide +kernel)
theorem count202:(classStarts 202).card=9053451:=by
  have e:=adjacent_band_count (r:=201) (by decide) (by decide) (by decide) (by decide) RunBandRow41.band202 RunBandRow40.band201
  exact recover_gain e gain (by decide +kernel)
#print axioms count57
end FourthKernel.RunStatistics.PureRunBoundary41
