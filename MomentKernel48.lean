import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row48
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 27 (231592050-base 48) (answerWord (build 48 231592050) 48 (231592050-base 48))=5545366360694672:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row48
