import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row14
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 21 (1737921-base 14) (answerWord (build 14 1737921) 14 (1737921-base 14))=1002645698962:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row14
