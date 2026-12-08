import RunBandRow34
import RunBandRow33
namespace FourthKernel.RunStatistics.PureRunBoundary34
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 23560490 (gainedWord RunBandRow34.word RunBandRow33.word 2531555 23560490)=146188:=by decide +kernel
theorem count50:(classStarts 50).card=4159720:=by
  have e:=adjacent_band_count (r:=49) (by decide) (by decide) (by decide) (by decide) RunBandRow34.band50 RunBandRow33.band49
  exact recover_gain e gain (by decide +kernel)
theorem count131:(classStarts 131).card=4159720:=by
  have e:=adjacent_band_count (r:=130) (by decide) (by decide) (by decide) (by decide) RunBandRow34.band131 RunBandRow33.band130
  exact recover_gain e gain (by decide +kernel)
theorem count195:(classStarts 195).card=4159720:=by
  have e:=adjacent_band_count (r:=194) (by decide) (by decide) (by decide) (by decide) RunBandRow34.band195 RunBandRow33.band194
  exact recover_gain e gain (by decide +kernel)
#print axioms count50
end FourthKernel.RunStatistics.PureRunBoundary34
