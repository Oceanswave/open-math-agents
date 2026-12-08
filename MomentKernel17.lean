import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row17
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 22 (2625876-base 17) (answerWord (build 17 2625876) 17 (2625876-base 17))=1817001586124:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row17
