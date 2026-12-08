import SliceMoment86Part1Pop
import SliceMoment86Part1High
import SliceMoment86Part1A
import SliceMoment86Part1B
import SliceMoment86Part1C
import CrossSliceMoments
set_option maxRecDepth 50000
set_option maxHeartbeats 80000000
open PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthWindows PrimeFourthBand PrimeFourthCover FourthKernel.Moments
namespace FourthKernel.Moments.SliceMoment86Part1
theorem weighted:weightedPopulation 27 119293045 (lastSlice 5 70 940538346 477172178 1179124435 119293044 119293045)=1125712605879846:=by
  exact checked_six (PrimeFourthUniversal.Cross.cap_fit _ _) (by decide) (by decide) (by decide) ((tight_high_eq ..).symm.trans valHigh) ((short_stripe_eq (k:=27) (j:=0) (by decide) (by decide) (by decide) (PrimeFourthUniversal.Cross.cap_fit _ _)).symm.trans ((tight_stripe_eq ..).symm.trans valA)) ((short_stripe_eq (k:=27) (j:=2) (by decide) (by decide) (by decide) (PrimeFourthUniversal.Cross.cap_fit _ _)).symm.trans ((tight_stripe_eq ..).symm.trans valB)) ((short_stripe_eq (k:=27) (j:=4) (by decide) (by decide) (by decide) (PrimeFourthUniversal.Cross.cap_fit _ _)).symm.trans ((tight_stripe_eq ..).symm.trans valC))
theorem cert:certified 70 1179124435:=by decide +kernel
end FourthKernel.Moments.SliceMoment86Part1
