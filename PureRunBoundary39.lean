import RunBandRow39
import RunBandRow38
namespace FourthKernel.RunStatistics.PureRunBoundary39
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 52515767 (gainedWord RunBandRow39.word RunBandRow38.word 4472013 52515767)=204709:=by decide +kernel
theorem count55:(classStarts 55).card=7402489:=by
  have e:=adjacent_band_count (r:=54) (by decide) (by decide) (by decide) (by decide) RunBandRow39.band55 RunBandRow38.band54
  exact recover_gain e gain (by decide +kernel)
theorem count136:(classStarts 136).card=7402489:=by
  have e:=adjacent_band_count (r:=135) (by decide) (by decide) (by decide) (by decide) RunBandRow39.band136 RunBandRow38.band135
  exact recover_gain e gain (by decide +kernel)
theorem count200:(classStarts 200).card=7402489:=by
  have e:=adjacent_band_count (r:=199) (by decide) (by decide) (by decide) (by decide) RunBandRow39.band200 RunBandRow38.band199
  exact recover_gain e gain (by decide +kernel)
#print axioms count55
end FourthKernel.RunStatistics.PureRunBoundary39
