import StrictMomentWords
import Full150
import WeightStripes
open PrimeFourthWide PrimeFourthWindows R150 FourthKernel.Moments
namespace FourthKernel.Moments.FastMarked150
set_option maxRecDepth 45000 in
set_option maxHeartbeats 80000000 in
theorem vC:smallStripe 390996067 (marked 390996067 steps base 150) 4=3435380320:=by
  rw [←fastMarked_eq]
  rw [←tight_stripe_eq]
  decide +kernel
end FourthKernel.Moments.FastMarked150
