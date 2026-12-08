import RunBandRow47
import RunBandRow46
namespace FourthKernel.RunStatistics.PureRunBoundary47
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 84398201 (gainedWord RunBandRow47.word RunBandRow46.word 11458577 84398201)=272261:=by decide +kernel
theorem count63:(classStarts 63).card=15619477:=by
  have e:=adjacent_band_count (r:=62) (by decide) (by decide) (by decide) (by decide) RunBandRow47.band63 RunBandRow46.band62
  exact recover_gain e gain (by decide +kernel)
theorem count144:(classStarts 144).card=15619477:=by
  have e:=adjacent_band_count (r:=143) (by decide) (by decide) (by decide) (by decide) RunBandRow47.band144 RunBandRow46.band143
  exact recover_gain e gain (by decide +kernel)
theorem count208:(classStarts 208).card=15619477:=by
  have e:=adjacent_band_count (r:=207) (by decide) (by decide) (by decide) (by decide) RunBandRow47.band208 RunBandRow46.band207
  exact recover_gain e gain (by decide +kernel)
#print axioms count63
end FourthKernel.RunStatistics.PureRunBoundary47
