import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row50
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 28 (284296581-base 50) (answerWord (build 50 284296581) 50 (284296581-base 50))=8201442226636044:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row50
