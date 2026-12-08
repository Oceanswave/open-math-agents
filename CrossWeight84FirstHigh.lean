import StrictMomentWords
set_option maxRecDepth 45000
set_option maxHeartbeats 80000000
open PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthWindows PrimeFourthBand PrimeFourthCover FourthKernel.Moments
namespace FourthKernel.Moments.CrossFast84First
theorem valHigh:packedHigh 795740684 (firstPart 3 795740684 416535556)=1082106092988:=by
  rw [←tight_high_eq]
  decide +kernel
end FourthKernel.Moments.CrossFast84First
