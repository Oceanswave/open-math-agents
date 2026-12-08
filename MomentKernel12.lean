import WeightedPopulation
import CompactPure
namespace FourthKernel.Moments.Row12
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide
set_option maxRecDepth 35000 in
set_option maxHeartbeats 30000000 in
theorem weighted_word:weightedPopulation 21 (1664574-base 12) (answerWord (build 12 1664574) 12 (1664574-base 12))=1124809789414:=by decide +kernel
#print axioms weighted_word
end FourthKernel.Moments.Row12
