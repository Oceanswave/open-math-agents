import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row35
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 26 (54658333-base 35) (answerWord (build 35 54658333) 35 (54658333-base 35))=500568561564625:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row35
