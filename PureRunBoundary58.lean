import RunBandRow58
import RunBandRow57
namespace FourthKernel.RunStatistics.PureRunBoundary58
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 192932078 (gainedWord RunBandRow58.word RunBandRow57.word 26726033 192932078)=481618:=by decide +kernel
theorem count74:(classStarts 74).card=39896412:=by
  have e:=adjacent_band_count (r:=73) (by decide) (by decide) (by decide) (by decide) RunBandRow58.band74 RunBandRow57.band73
  exact recover_gain e gain (by decide +kernel)
theorem count219:(classStarts 219).card=39896412:=by
  have e:=adjacent_band_count (r:=218) (by decide) (by decide) (by decide) (by decide) RunBandRow58.band219 RunBandRow57.band218
  exact recover_gain e gain (by decide +kernel)
#print axioms count74
end FourthKernel.RunStatistics.PureRunBoundary58
