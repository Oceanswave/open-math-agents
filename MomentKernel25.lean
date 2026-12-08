import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row25
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 23 (10198523-base 25) (answerWord (build 25 10198523) 25 (10198523-base 25))=16266973969819:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row25
