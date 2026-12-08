import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row9
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 26 (35911354-base 9) (answerWord (build 9 35911354) 9 (35911354-base 9))=644037327611842:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row9
