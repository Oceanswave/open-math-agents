import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row43
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 27 (162130720-base 43) (answerWord (build 43 162130720) 43 (162130720-base 43))=4583177040834993:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row43
