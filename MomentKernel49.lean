import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row49
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 27 (257570548-base 49) (answerWord (build 49 257570548) 49 (257570548-base 49))=6825975928034121:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row49
