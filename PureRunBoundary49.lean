import RunBandRow49
import RunBandRow48
namespace FourthKernel.RunStatistics.PureRunBoundary49
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 105526600 (gainedWord RunBandRow49.word RunBandRow48.word 13595036 105526600)=294873:=by decide +kernel
theorem count65:(classStarts 65).card=18524639:=by
  have e:=adjacent_band_count (r:=64) (by decide) (by decide) (by decide) (by decide) RunBandRow49.band65 RunBandRow48.band64
  exact recover_gain e gain (by decide +kernel)
theorem count210:(classStarts 210).card=18524639:=by
  have e:=adjacent_band_count (r:=209) (by decide) (by decide) (by decide) (by decide) RunBandRow49.band210 RunBandRow48.band209
  exact recover_gain e gain (by decide +kernel)
#print axioms count65
end FourthKernel.RunStatistics.PureRunBoundary49
