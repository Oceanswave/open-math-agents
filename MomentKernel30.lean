import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row30
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 24 (22837521-base 30) (answerWord (build 30 22837521) 30 (22837521-base 30))=69271686334513:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row30
