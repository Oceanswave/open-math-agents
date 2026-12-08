import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row45
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 27 (162771074-base 45) (answerWord (build 45 162771074) 45 (162771074-base 45))=2643752135388744:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row45
