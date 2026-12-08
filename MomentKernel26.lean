import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row26
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 24 (11975044-base 26) (answerWord (build 26 11975044) 26 (11975044-base 26))=21482831431230:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row26
