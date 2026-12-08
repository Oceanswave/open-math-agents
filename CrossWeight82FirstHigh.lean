import StrictMomentWords
set_option maxRecDepth 45000
set_option maxHeartbeats 80000000
open PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthWindows PrimeFourthBand PrimeFourthCover FourthKernel.Moments
namespace FourthKernel.Moments.CrossFast82First
theorem valHigh:packedHigh 669228657 (firstPart 1 669228657 566501024)=211630765:=by
  rw [←tight_high_eq]
  decide +kernel
end FourthKernel.Moments.CrossFast82First
