import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row15
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 21 (2020438-base 15) (answerWord (build 15 2020438) 15 (2020438-base 15))=1289191245108:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row15
