import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row31
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 25 (27808395-base 31) (answerWord (build 31 27808395) 31 (27808395-base 31))=113833654794886:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row31
