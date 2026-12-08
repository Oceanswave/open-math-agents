import SliceMoment87Part3Pop
import SliceMoment87Part3High
import SliceMoment87Part3A
import SliceMoment87Part3B
import SliceMoment87Part3C
import CrossSliceMoments
set_option maxRecDepth 50000
set_option maxHeartbeats 80000000
open PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthWindows PrimeFourthBand PrimeFourthCover FourthKernel.Moments
namespace FourthKernel.Moments.SliceMoment87Part3
theorem weighted:weightedPopulation 27 99129630 (lastSlice 6 71 1021192007 396518517 1417710524 297388887 99129630)=4892502377556920:=by
  exact checked_six (PrimeFourthUniversal.Cross.cap_fit _ _) (by decide) (by decide) (by decide) ((tight_high_eq ..).symm.trans valHigh) ((short_stripe_eq (k:=27) (j:=0) (by decide) (by decide) (by decide) (PrimeFourthUniversal.Cross.cap_fit _ _)).symm.trans ((tight_stripe_eq ..).symm.trans valA)) ((short_stripe_eq (k:=27) (j:=2) (by decide) (by decide) (by decide) (PrimeFourthUniversal.Cross.cap_fit _ _)).symm.trans ((tight_stripe_eq ..).symm.trans valB)) ((short_stripe_eq (k:=27) (j:=4) (by decide) (by decide) (by decide) (PrimeFourthUniversal.Cross.cap_fit _ _)).symm.trans ((tight_stripe_eq ..).symm.trans valC))
theorem cert:certified 71 1417710524:=by decide +kernel
end FourthKernel.Moments.SliceMoment87Part3
