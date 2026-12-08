import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row23
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 23 (7595736-base 23) (answerWord (build 23 7595736) 23 (7595736-base 23))=10888104785862:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row23
