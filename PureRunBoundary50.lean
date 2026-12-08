import RunBandRow50
import RunBandRow49
namespace FourthKernel.RunStatistics.PureRunBoundary50
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 117449254 (gainedWord RunBandRow50.word RunBandRow49.word 14055844 117449254)=310329:=by decide +kernel
theorem count66:(classStarts 66).card=20190722:=by
  have e:=adjacent_band_count (r:=65) (by decide) (by decide) (by decide) (by decide) RunBandRow50.band66 RunBandRow49.band65
  exact recover_gain e gain (by decide +kernel)
theorem count211:(classStarts 211).card=20190722:=by
  have e:=adjacent_band_count (r:=210) (by decide) (by decide) (by decide) (by decide) RunBandRow50.band211 RunBandRow49.band210
  exact recover_gain e gain (by decide +kernel)
#print axioms count66
end FourthKernel.RunStatistics.PureRunBoundary50
