import JointBoundary62Part0
import RunBandRow62
import RunBandRow61
namespace FourthKernel.RunStatistics.PureRunBoundary62
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 317550927 (gainedWord RunBandRow62.word RunBandRow61.word 39991354 317550927)=540880:=by
  rw [whole_pop_gains]
  rw [JointBoundary62Part0.exact_gain]

theorem count78:(classStarts 78).card=53814666:=by
  have e:=adjacent_band_count (r:=77) (by decide) (by decide) (by decide) (by decide) RunBandRow62.band78 RunBandRow61.band77
  exact recover_gain e gain (by decide +kernel)
theorem count223:(classStarts 223).card=53814666:=by
  have e:=adjacent_band_count (r:=222) (by decide) (by decide) (by decide) (by decide) RunBandRow62.band223 RunBandRow61.band222
  exact recover_gain e gain (by decide +kernel)
#print axioms count78
end FourthKernel.RunStatistics.PureRunBoundary62
