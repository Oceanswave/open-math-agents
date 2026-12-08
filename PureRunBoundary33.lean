import RunBandRow33
import RunBandRow32
namespace FourthKernel.RunStatistics.PureRunBoundary33
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 19816468 (gainedWord RunBandRow33.word RunBandRow32.word 2166190 19816468)=137683:=by decide +kernel
theorem count49:(classStarts 49).card=3689628:=by
  have e:=adjacent_band_count (r:=48) (by decide) (by decide) (by decide) (by decide) RunBandRow33.band49 RunBandRow32.band48
  exact recover_gain e gain (by decide +kernel)
theorem count130:(classStarts 130).card=3689628:=by
  have e:=adjacent_band_count (r:=129) (by decide) (by decide) (by decide) (by decide) RunBandRow33.band130 RunBandRow32.band129
  exact recover_gain e gain (by decide +kernel)
theorem count194:(classStarts 194).card=3689628:=by
  have e:=adjacent_band_count (r:=193) (by decide) (by decide) (by decide) (by decide) RunBandRow33.band194 RunBandRow32.band193
  exact recover_gain e gain (by decide +kernel)
#print axioms count49
end FourthKernel.RunStatistics.PureRunBoundary33
