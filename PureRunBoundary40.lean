import RunBandRow40
import RunBandRow39
namespace FourthKernel.RunStatistics.PureRunBoundary40
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 59250901 (gainedWord RunBandRow40.word RunBandRow39.word 5545264 59250901)=212666:=by decide +kernel
theorem count56:(classStarts 56).card=8196780:=by
  have e:=adjacent_band_count (r:=55) (by decide) (by decide) (by decide) (by decide) RunBandRow40.band56 RunBandRow39.band55
  exact recover_gain e gain (by decide +kernel)
theorem count137:(classStarts 137).card=8196780:=by
  have e:=adjacent_band_count (r:=136) (by decide) (by decide) (by decide) (by decide) RunBandRow40.band137 RunBandRow39.band136
  exact recover_gain e gain (by decide +kernel)
theorem count201:(classStarts 201).card=8196780:=by
  have e:=adjacent_band_count (r:=200) (by decide) (by decide) (by decide) (by decide) RunBandRow40.band201 RunBandRow39.band200
  exact recover_gain e gain (by decide +kernel)
#print axioms count56
end FourthKernel.RunStatistics.PureRunBoundary40
