import RunBandRow55
import RunBandRow54
namespace FourthKernel.RunStatistics.PureRunBoundary55
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 191925953 (gainedWord RunBandRow55.word RunBandRow54.word 22473252 191925953)=419210:=by decide +kernel
theorem count71:(classStarts 71).card=31179036:=by
  have e:=adjacent_band_count (r:=70) (by decide) (by decide) (by decide) (by decide) RunBandRow55.band71 RunBandRow54.band70
  exact recover_gain e gain (by decide +kernel)
theorem count216:(classStarts 216).card=31179036:=by
  have e:=adjacent_band_count (r:=215) (by decide) (by decide) (by decide) (by decide) RunBandRow55.band216 RunBandRow54.band215
  exact recover_gain e gain (by decide +kernel)
#print axioms count71
end FourthKernel.RunStatistics.PureRunBoundary55
