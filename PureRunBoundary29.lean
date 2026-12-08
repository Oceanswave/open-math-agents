import RunBandRow29
import RunBandRow28
namespace FourthKernel.RunStatistics.PureRunBoundary29
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 9862135 (gainedWord RunBandRow29.word RunBandRow28.word 1227083 9862135)=120078:=by decide +kernel
theorem count45:(classStarts 45).card=2279688:=by
  have e:=adjacent_band_count (r:=44) (by decide) (by decide) (by decide) (by decide) RunBandRow29.band45 RunBandRow28.band44
  exact recover_gain e gain (by decide +kernel)
theorem count126:(classStarts 126).card=2279688:=by
  have e:=adjacent_band_count (r:=125) (by decide) (by decide) (by decide) (by decide) RunBandRow29.band126 RunBandRow28.band125
  exact recover_gain e gain (by decide +kernel)
theorem count190:(classStarts 190).card=2279688:=by
  have e:=adjacent_band_count (r:=189) (by decide) (by decide) (by decide) (by decide) RunBandRow29.band190 RunBandRow28.band189
  exact recover_gain e gain (by decide +kernel)
#print axioms count45
end FourthKernel.RunStatistics.PureRunBoundary29
