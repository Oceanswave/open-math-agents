import RunBandRow57
import RunBandRow56
namespace FourthKernel.RunStatistics.PureRunBoundary57
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 159248414 (gainedWord RunBandRow57.word RunBandRow56.word 25978498 159248414)=463033:=by decide +kernel
theorem count73:(classStarts 73).card=36810343:=by
  have e:=adjacent_band_count (r:=72) (by decide) (by decide) (by decide) (by decide) RunBandRow57.band73 RunBandRow56.band72
  exact recover_gain e gain (by decide +kernel)
theorem count218:(classStarts 218).card=36810343:=by
  have e:=adjacent_band_count (r:=217) (by decide) (by decide) (by decide) (by decide) RunBandRow57.band218 RunBandRow56.band217
  exact recover_gain e gain (by decide +kernel)
#print axioms count73
end FourthKernel.RunStatistics.PureRunBoundary57
