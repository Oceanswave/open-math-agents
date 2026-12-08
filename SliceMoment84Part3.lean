import SliceMoment84Part3Pop
import SliceMoment84Part3High
import SliceMoment84Part3A
import SliceMoment84Part3B
import SliceMoment84Part3C
import CrossSliceMoments
set_option maxRecDepth 50000
set_option maxHeartbeats 80000000
open PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthWindows PrimeFourthBand PrimeFourthCover FourthKernel.Moments
namespace FourthKernel.Moments.SliceMoment84Part3
theorem weighted:weightedPopulation 27 104133889 (lastSlice 3 68 795740684 416535556 1212276240 312401667 104133889)=5421848684301671:=by
  exact checked_six (PrimeFourthUniversal.Cross.cap_fit _ _) (by decide) (by decide) (by decide) ((tight_high_eq ..).symm.trans valHigh) ((short_stripe_eq (k:=27) (j:=0) (by decide) (by decide) (by decide) (PrimeFourthUniversal.Cross.cap_fit _ _)).symm.trans ((tight_stripe_eq ..).symm.trans valA)) ((short_stripe_eq (k:=27) (j:=2) (by decide) (by decide) (by decide) (PrimeFourthUniversal.Cross.cap_fit _ _)).symm.trans ((tight_stripe_eq ..).symm.trans valB)) ((short_stripe_eq (k:=27) (j:=4) (by decide) (by decide) (by decide) (PrimeFourthUniversal.Cross.cap_fit _ _)).symm.trans ((tight_stripe_eq ..).symm.trans valC))
theorem cert:certified 68 1212276240:=by decide +kernel
end FourthKernel.Moments.SliceMoment84Part3
