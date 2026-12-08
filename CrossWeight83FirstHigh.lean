import StrictMomentWords
set_option maxRecDepth 45000
set_option maxHeartbeats 80000000
open PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthWindows PrimeFourthBand PrimeFourthCover FourthKernel.Moments
namespace FourthKernel.Moments.CrossFast83First
theorem valHigh:packedHigh 731043172 (firstPart 2 731043172 612423849)=21446217558:=by
  rw [←tight_high_eq]
  decide +kernel
end FourthKernel.Moments.CrossFast83First
