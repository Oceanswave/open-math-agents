import SliceMoment83Part2Pop
import SliceMoment83Part2High
import SliceMoment83Part2A
import SliceMoment83Part2B
import SliceMoment83Part2C
import CrossSliceMoments
set_option maxRecDepth 50000
set_option maxHeartbeats 80000000
open PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthWindows PrimeFourthBand PrimeFourthCover FourthKernel.Moments
namespace FourthKernel.Moments.SliceMoment83Part2
theorem weighted:weightedPopulation 28 153105962 (lastSlice 2 67 731043172 612423849 1190361058 306211924 153105962)=11720715385289617:=by
  exact checked_six (PrimeFourthUniversal.Cross.cap_fit _ _) (by decide) (by decide) (by decide) ((tight_high_eq ..).symm.trans valHigh) ((short_stripe_eq (k:=28) (j:=0) (by decide) (by decide) (by decide) (PrimeFourthUniversal.Cross.cap_fit _ _)).symm.trans ((tight_stripe_eq ..).symm.trans valA)) ((short_stripe_eq (k:=28) (j:=2) (by decide) (by decide) (by decide) (PrimeFourthUniversal.Cross.cap_fit _ _)).symm.trans ((tight_stripe_eq ..).symm.trans valB)) ((short_stripe_eq (k:=28) (j:=4) (by decide) (by decide) (by decide) (PrimeFourthUniversal.Cross.cap_fit _ _)).symm.trans ((tight_stripe_eq ..).symm.trans valC))
theorem cert:certified 67 1190361058:=by decide +kernel
end FourthKernel.Moments.SliceMoment83Part2
