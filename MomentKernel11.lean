import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row11
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 21 (1796974-base 11) (answerWord (build 11 1796974) 11 (1796974-base 11))=1407675132404:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row11
