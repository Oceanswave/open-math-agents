import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row13
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 21 (1625470-base 13) (answerWord (build 13 1625470) 13 (1625470-base 13))=968113279205:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row13
