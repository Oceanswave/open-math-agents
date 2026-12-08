import RunBandRow56
import RunBandRow55
import PaddedRunBands
namespace FourthKernel.RunStatistics.PureRunBoundary56
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 209470535 (gainedWord (padWord RunBandRow56.word 185226912 24243623) RunBandRow55.word 24530581 209470535)=440823:=by decide +kernel
theorem count72:(classStarts 72).card=33904891:=by
  have e:=adjacent_band_count (r:=71) (by decide) (by decide) (by decide) (by decide) (raise_band (e:=473062584) (by decide) (by decide) RunBandRow56.band72) RunBandRow55.band71
  exact recover_gain e gain (by decide +kernel)
theorem count217:(classStarts 217).card=33904891:=by
  have e:=adjacent_band_count (r:=216) (by decide) (by decide) (by decide) (by decide) (raise_band (e:=473062586) (by decide) (by decide) RunBandRow56.band217) RunBandRow55.band216
  exact recover_gain e gain (by decide +kernel)
#print axioms count72
end FourthKernel.RunStatistics.PureRunBoundary56
