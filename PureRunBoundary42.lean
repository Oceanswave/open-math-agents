import RunBandRow42
import RunBandRow41
namespace FourthKernel.RunStatistics.PureRunBoundary42
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 74845004 (gainedWord RunBandRow42.word RunBandRow41.word 6275577 74845004)=229909:=by decide +kernel
theorem count58:(classStarts 58).card=9972357:=by
  have e:=adjacent_band_count (r:=57) (by decide) (by decide) (by decide) (by decide) RunBandRow42.band58 RunBandRow41.band57
  exact recover_gain e gain (by decide +kernel)
theorem count139:(classStarts 139).card=9972357:=by
  have e:=adjacent_band_count (r:=138) (by decide) (by decide) (by decide) (by decide) RunBandRow42.band139 RunBandRow41.band138
  exact recover_gain e gain (by decide +kernel)
theorem count203:(classStarts 203).card=9972357:=by
  have e:=adjacent_band_count (r:=202) (by decide) (by decide) (by decide) (by decide) RunBandRow42.band203 RunBandRow41.band202
  exact recover_gain e gain (by decide +kernel)
#print axioms count58
end FourthKernel.RunStatistics.PureRunBoundary42
