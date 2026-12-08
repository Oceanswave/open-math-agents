import StrictMomentWords
set_option maxRecDepth 45000
set_option maxHeartbeats 80000000
open PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthWindows PrimeFourthBand PrimeFourthCover FourthKernel.Moments
namespace FourthKernel.Moments.CrossFast86First
theorem valHigh:packedHigh 940538346 (firstPart 5 940538346 477172178)=849204124088223:=by
  rw [←tight_high_eq]
  decide +kernel
end FourthKernel.Moments.CrossFast86First
