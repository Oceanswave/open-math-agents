import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row32
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 25 (33589595-base 32) (answerWord (build 32 33589595) 32 (33589595-base 32))=176817583179441:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row32
