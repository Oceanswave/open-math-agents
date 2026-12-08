import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row28
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 24 (16392152-base 28) (answerWord (build 28 16392152) 28 (16392152-base 28))=36328527680295:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row28
