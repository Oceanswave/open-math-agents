import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row27
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 24 (14091985-base 27) (answerWord (build 27 14091985) 27 (14091985-base 27))=29021847309247:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row27
