import StrictMomentWords
import Full151
open PrimeFourthWide PrimeFourthWindows R151 FourthKernel.Moments
namespace FourthKernel.Moments.FastMarked151
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem lane0:ones 430987421 ((marked 430987421 steps base 151) &&& periodMask 430987421 0)=168949550:=by
  rw [←fastMarked_eq]
  decide +kernel
end FourthKernel.Moments.FastMarked151
