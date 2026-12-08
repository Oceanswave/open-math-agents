import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row40
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 27 (113359891-base 40) (answerWord (build 40 113359891) 40 (113359891-base 40))=2280781816042549:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row40
