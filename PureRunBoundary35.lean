import RunBandRow35
import RunBandRow34
namespace FourthKernel.RunStatistics.PureRunBoundary35
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 27153521 (gainedWord RunBandRow35.word RunBandRow34.word 2941299 27153521)=156588:=by decide +kernel
theorem count51:(classStarts 51).card=4691949:=by
  have e:=adjacent_band_count (r:=50) (by decide) (by decide) (by decide) (by decide) RunBandRow35.band51 RunBandRow34.band50
  exact recover_gain e gain (by decide +kernel)
theorem count132:(classStarts 132).card=4691949:=by
  have e:=adjacent_band_count (r:=131) (by decide) (by decide) (by decide) (by decide) RunBandRow35.band132 RunBandRow34.band131
  exact recover_gain e gain (by decide +kernel)
theorem count196:(classStarts 196).card=4691949:=by
  have e:=adjacent_band_count (r:=195) (by decide) (by decide) (by decide) (by decide) RunBandRow35.band196 RunBandRow34.band195
  exact recover_gain e gain (by decide +kernel)
#print axioms count51
end FourthKernel.RunStatistics.PureRunBoundary35
