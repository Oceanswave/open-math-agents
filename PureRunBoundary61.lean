import JointBoundary61Part0
import RunBandRow61
import RunBandRow60
namespace FourthKernel.RunStatistics.PureRunBoundary61
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 281954253 (gainedWord RunBandRow61.word RunBandRow60.word 38978966 281954253)=527722:=by
  rw [whole_pop_gains]
  rw [JointBoundary61Part0.exact_gain]

theorem count77:(classStarts 77).card=50075134:=by
  have e:=adjacent_band_count (r:=76) (by decide) (by decide) (by decide) (by decide) RunBandRow61.band77 RunBandRow60.band76
  exact recover_gain e gain (by decide +kernel)
theorem count222:(classStarts 222).card=50075134:=by
  have e:=adjacent_band_count (r:=221) (by decide) (by decide) (by decide) (by decide) RunBandRow61.band222 RunBandRow60.band221
  exact recover_gain e gain (by decide +kernel)
#print axioms count77
end FourthKernel.RunStatistics.PureRunBoundary61
