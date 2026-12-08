import JointBoundary63Part0
import RunBandRow63
import RunBandRow62
namespace FourthKernel.RunStatistics.PureRunBoundary63
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 356129425 (gainedWord RunBandRow63.word RunBandRow62.word 42075163 356129425)=556065:=by
  rw [whole_pop_gains]
  rw [JointBoundary63Part0.exact_gain]

theorem count79:(classStarts 79).card=57729345:=by
  have e:=adjacent_band_count (r:=78) (by decide) (by decide) (by decide) (by decide) RunBandRow63.band79 RunBandRow62.band78
  exact recover_gain e gain (by decide +kernel)
theorem count224:(classStarts 224).card=57729345:=by
  have e:=adjacent_band_count (r:=223) (by decide) (by decide) (by decide) (by decide) RunBandRow63.band224 RunBandRow62.band223
  exact recover_gain e gain (by decide +kernel)
#print axioms count79
end FourthKernel.RunStatistics.PureRunBoundary63
