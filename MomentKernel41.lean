import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row41
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 27 (127415735-base 41) (answerWord (build 41 127415735) 41 (127415735-base 41))=2829243967613399:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row41
