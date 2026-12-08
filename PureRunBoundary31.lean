import RunBandRow31
import RunBandRow30
namespace FourthKernel.RunStatistics.PureRunBoundary31
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 13284269 (gainedWord RunBandRow31.word RunBandRow30.word 1555421 13284269)=127210:=by decide +kernel
theorem count47:(classStarts 47).card=2910888:=by
  have e:=adjacent_band_count (r:=46) (by decide) (by decide) (by decide) (by decide) RunBandRow31.band47 RunBandRow30.band46
  exact recover_gain e gain (by decide +kernel)
theorem count128:(classStarts 128).card=2910888:=by
  have e:=adjacent_band_count (r:=127) (by decide) (by decide) (by decide) (by decide) RunBandRow31.band128 RunBandRow30.band127
  exact recover_gain e gain (by decide +kernel)
theorem count192:(classStarts 192).card=2910888:=by
  have e:=adjacent_band_count (r:=191) (by decide) (by decide) (by decide) (by decide) RunBandRow31.band192 RunBandRow30.band191
  exact recover_gain e gain (by decide +kernel)
#print axioms count47
end FourthKernel.RunStatistics.PureRunBoundary31
