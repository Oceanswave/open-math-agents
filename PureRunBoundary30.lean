import RunBandRow30
import RunBandRow29
namespace FourthKernel.RunStatistics.PureRunBoundary30
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 11089922 (gainedWord RunBandRow30.word RunBandRow29.word 1467814 11089922)=123519:=by decide +kernel
theorem count46:(classStarts 46).card=2581434:=by
  have e:=adjacent_band_count (r:=45) (by decide) (by decide) (by decide) (by decide) RunBandRow30.band46 RunBandRow29.band45
  exact recover_gain e gain (by decide +kernel)
theorem count127:(classStarts 127).card=2581434:=by
  have e:=adjacent_band_count (r:=126) (by decide) (by decide) (by decide) (by decide) RunBandRow30.band127 RunBandRow29.band126
  exact recover_gain e gain (by decide +kernel)
theorem count191:(classStarts 191).card=2581434:=by
  have e:=adjacent_band_count (r:=190) (by decide) (by decide) (by decide) (by decide) RunBandRow30.band191 RunBandRow29.band190
  exact recover_gain e gain (by decide +kernel)
#print axioms count46
end FourthKernel.RunStatistics.PureRunBoundary30
