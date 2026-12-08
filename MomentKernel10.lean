import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row10
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 21 (2094317-base 10) (answerWord (build 10 2094317) 10 (2094317-base 10))=2008051388547:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row10
