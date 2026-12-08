import StrictMomentWords
import Full151
import WeightStripes
open PrimeFourthWide PrimeFourthWindows R151 FourthKernel.Moments
namespace FourthKernel.Moments.FastMarked151
set_option maxRecDepth 45000 in
set_option maxHeartbeats 80000000 in
theorem vC:smallStripe 430987421 (marked 430987421 steps base 151) 4=8109556704:=by
  rw [←fastMarked_eq]
  rw [←tight_stripe_eq]
  decide +kernel
end FourthKernel.Moments.FastMarked151
