import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row42
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 27 (143953760-base 42) (answerWord (build 42 143953760) 42 (143953760-base 42))=3602455591437822:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row42
