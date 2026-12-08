import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row18
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 22 (3211149-base 18) (answerWord (build 18 3211149) 18 (3211149-base 18))=2684047670775:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row18
