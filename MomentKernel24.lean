import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row24
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 23 (8837457-base 24) (answerWord (build 24 8837457) 24 (8837457-base 24))=13510626969181:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row24
