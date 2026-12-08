import Marked151Lane0
import Marked151Lane1
import StrictMomentWords
import Full151
import WeightStripes
open PrimeFourthWide PrimeFourthWindows R151 FourthKernel.Moments
namespace FourthKernel.Moments.FastMarked151
set_option maxRecDepth 45000 in
set_option maxHeartbeats 80000000 in
theorem vA:smallStripe 430987421 (marked 430987421 steps base 151) 0=506860222:=by
  unfold smallStripe
  rw [lane0,lane1]
  decide
end FourthKernel.Moments.FastMarked151
