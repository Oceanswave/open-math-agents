import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row39
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 26 (99764855-base 39) (answerWord (build 39 99764855) 39 (99764855-base 39))=1790971748856586:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row39
