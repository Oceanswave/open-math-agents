import JointBoundary64Part0
import RunBandRow64
import RunBandRow63
namespace FourthKernel.RunStatistics.PureRunBoundary64
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
theorem gain:ones 392084109 (gainedWord RunBandRow64.word RunBandRow63.word 50015053 392084109)=571702:=by
  rw [whole_pop_gains]
  rw [JointBoundary64Part0.exact_gain]

theorem count80:(classStarts 80).card=61869860:=by
  have e:=adjacent_band_count (r:=79) (by decide) (by decide) (by decide) (by decide) RunBandRow64.band80 RunBandRow63.band79
  exact recover_gain e gain (by decide +kernel)
theorem count225:(classStarts 225).card=61869860:=by
  have e:=adjacent_band_count (r:=224) (by decide) (by decide) (by decide) (by decide) RunBandRow64.band225 RunBandRow63.band224
  exact recover_gain e gain (by decide +kernel)
#print axioms count80
end FourthKernel.RunStatistics.PureRunBoundary64
