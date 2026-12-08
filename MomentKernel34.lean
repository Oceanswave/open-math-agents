import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row34
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 25 (46399502-base 34) (answerWord (build 34 46399502) 34 (46399502-base 34))=350814766042511:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row34
