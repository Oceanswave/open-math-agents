import StrictMomentWords
import Full150
import WeightStripes
open PrimeFourthWide PrimeFourthWindows R150 FourthKernel.Moments
namespace FourthKernel.Moments.FastMarked150
set_option maxRecDepth 45000 in
set_option maxHeartbeats 80000000 in
theorem vB:smallStripe 390996067 (marked 390996067 steps base 150) 2=858834852:=by
  rw [←fastMarked_eq]
  rw [←tight_stripe_eq]
  decide +kernel
end FourthKernel.Moments.FastMarked150
