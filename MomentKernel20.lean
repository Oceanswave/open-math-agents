import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row20
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 22 (4550860-base 20) (answerWord (build 20 4550860) 20 (4550860-base 20))=4811737221469:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row20
