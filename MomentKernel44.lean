import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row44
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 27 (182065514-base 44) (answerWord (build 44 182065514) 44 (182065514-base 44))=5713400504138533:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row44
