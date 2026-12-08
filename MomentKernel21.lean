import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row21
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 22 (5247412-base 21) (answerWord (build 21 5247412) 21 (5247412-base 21))=5703281045947:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row21
