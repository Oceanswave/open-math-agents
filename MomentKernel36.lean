import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row36
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 26 (64962389-base 36) (answerWord (build 36 64962389) 36 (64962389-base 36))=743416539241701:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row36
