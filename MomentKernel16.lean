import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row16
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 21 (2258117-base 16) (answerWord (build 16 2258117) 16 (2258117-base 16))=1450712195217:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row16
