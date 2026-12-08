import RunBandRow32
import RunBandRow31
namespace FourthKernel.RunStatistics.PureRunBoundary32
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 16201458 (gainedWord RunBandRow32.word RunBandRow31.word 2053685 16201458)=131623:=by decide +kernel
theorem count48:(classStarts 48).card=3279372:=by
  have e:=adjacent_band_count (r:=47) (by decide) (by decide) (by decide) (by decide) RunBandRow32.band48 RunBandRow31.band47
  exact recover_gain e gain (by decide +kernel)
theorem count129:(classStarts 129).card=3279372:=by
  have e:=adjacent_band_count (r:=128) (by decide) (by decide) (by decide) (by decide) RunBandRow32.band129 RunBandRow31.band128
  exact recover_gain e gain (by decide +kernel)
theorem count193:(classStarts 193).card=3279372:=by
  have e:=adjacent_band_count (r:=192) (by decide) (by decide) (by decide) (by decide) RunBandRow32.band193 RunBandRow31.band192
  exact recover_gain e gain (by decide +kernel)
#print axioms count48
end FourthKernel.RunStatistics.PureRunBoundary32
