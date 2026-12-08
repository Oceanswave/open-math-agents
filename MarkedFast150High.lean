import StrictMomentWords
import Full150
import WeightStripes
open PrimeFourthWide PrimeFourthWindows R150 FourthKernel.Moments
namespace FourthKernel.Moments.FastMarked150
set_option maxRecDepth 45000 in
set_option maxHeartbeats 80000000 in
theorem vHigh:packedHigh 390996067 (marked 390996067 steps base 150)=660512506416614:=by
  rw [←fastMarked_eq]
  rw [←tight_high_eq]
  decide +kernel
end FourthKernel.Moments.FastMarked150
