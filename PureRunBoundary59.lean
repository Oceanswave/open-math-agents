import RunBandRow59
import RunBandRow58
namespace FourthKernel.RunStatistics.PureRunBoundary59
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 224038048 (gainedWord RunBandRow59.word RunBandRow58.word 30708545 224038048)=498423:=by decide +kernel
theorem count75:(classStarts 75).card=43127617:=by
  have e:=adjacent_band_count (r:=74) (by decide) (by decide) (by decide) (by decide) RunBandRow59.band75 RunBandRow58.band74
  exact recover_gain e gain (by decide +kernel)
theorem count220:(classStarts 220).card=43127617:=by
  have e:=adjacent_band_count (r:=219) (by decide) (by decide) (by decide) (by decide) RunBandRow59.band220 RunBandRow58.band219
  exact recover_gain e gain (by decide +kernel)
#print axioms count75
end FourthKernel.RunStatistics.PureRunBoundary59
