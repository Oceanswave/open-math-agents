import RunBandRow46
import RunBandRow45
namespace FourthKernel.RunStatistics.PureRunBoundary46
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 74039635 (gainedWord RunBandRow46.word RunBandRow45.word 11063491 74039635)=264093:=by decide +kernel
theorem count62:(classStarts 62).card=14343367:=by
  have e:=adjacent_band_count (r:=61) (by decide) (by decide) (by decide) (by decide) RunBandRow46.band62 RunBandRow45.band61
  exact recover_gain e gain (by decide +kernel)
theorem count143:(classStarts 143).card=14343367:=by
  have e:=adjacent_band_count (r:=142) (by decide) (by decide) (by decide) (by decide) RunBandRow46.band143 RunBandRow45.band142
  exact recover_gain e gain (by decide +kernel)
theorem count207:(classStarts 207).card=14343367:=by
  have e:=adjacent_band_count (r:=206) (by decide) (by decide) (by decide) (by decide) RunBandRow46.band207 RunBandRow45.band206
  exact recover_gain e gain (by decide +kernel)
#print axioms count62
end FourthKernel.RunStatistics.PureRunBoundary46
