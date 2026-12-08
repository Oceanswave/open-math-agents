import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row22
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 23 (6470462-base 22) (answerWord (build 22 6470462) 22 (6470462-base 22))=8598368645084:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row22
