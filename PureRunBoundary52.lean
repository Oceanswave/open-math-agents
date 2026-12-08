import RunBandRow52
import RunBandRow51
namespace FourthKernel.RunStatistics.PureRunBoundary52
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 140168847 (gainedWord RunBandRow52.word RunBandRow51.word 18176960 140168847)=350179:=by decide +kernel
theorem count68:(classStarts 68).card=24055411:=by
  have e:=adjacent_band_count (r:=67) (by decide) (by decide) (by decide) (by decide) RunBandRow52.band68 RunBandRow51.band67
  exact recover_gain e gain (by decide +kernel)
theorem count213:(classStarts 213).card=24055411:=by
  have e:=adjacent_band_count (r:=212) (by decide) (by decide) (by decide) (by decide) RunBandRow52.band213 RunBandRow51.band212
  exact recover_gain e gain (by decide +kernel)
#print axioms count68
end FourthKernel.RunStatistics.PureRunBoundary52
