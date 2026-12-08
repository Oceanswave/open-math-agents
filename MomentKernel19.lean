import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row19
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 22 (3819727-base 19) (answerWord (build 19 3819727) 19 (3819727-base 19))=3589187559062:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row19
