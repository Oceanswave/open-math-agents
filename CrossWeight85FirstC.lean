import StrictMomentWords
set_option maxRecDepth 45000
set_option maxHeartbeats 80000000
open PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthWindows PrimeFourthBand PrimeFourthCover FourthKernel.Moments
namespace FourthKernel.Moments.CrossFast85First
theorem valC:smallStripe 864950318 (firstPart 4 864950318 442723533) 4=136029776:=by
  rw [←tight_stripe_eq]
  decide +kernel
end FourthKernel.Moments.CrossFast85First
