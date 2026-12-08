import Solo7Slice1Pop
import Solo7Slice1High
import Solo7Slice1A
import Solo7Slice1B
import Solo7Slice1C
import SoloWindowCertificates
set_option maxRecDepth 50000
set_option maxHeartbeats 80000000
open PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthWindows PrimeFourthBand PrimeFourthCover FourthKernel.Moments FullCountInput
namespace FourthKernel.Moments.Solo7Slice1
theorem weighted:weightedPopulation 28 179075275 (soloSlice 7 358155744 179075275 179075275)=16033951041188778:=by
  exact checked_six (PrimeFourthUniversal.Cross.cap_fit _ _) (by decide) (by decide) (by decide) ((tight_high_eq ..).symm.trans valHigh) ((short_stripe_eq (k:=28) (j:=0) (by decide) (by decide) (by decide) (PrimeFourthUniversal.Cross.cap_fit _ _)).symm.trans ((tight_stripe_eq ..).symm.trans valA)) ((short_stripe_eq (k:=28) (j:=2) (by decide) (by decide) (by decide) (PrimeFourthUniversal.Cross.cap_fit _ _)).symm.trans ((tight_stripe_eq ..).symm.trans valB)) ((short_stripe_eq (k:=28) (j:=4) (by decide) (by decide) (by decide) (PrimeFourthUniversal.Cross.cap_fit _ _)).symm.trans ((tight_stripe_eq ..).symm.trans valC))
theorem cert:certified 7 358155744:=by decide +kernel
end FourthKernel.Moments.Solo7Slice1
