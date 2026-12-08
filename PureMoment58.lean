import PureStripe58At0
import PureStripe58At4
import PureStripe58At8
import PureStripe58At12
import PureStripe58At16
import PureStripe58At20
import PureStripe58At24
import PureCase58
import CertifiedIndexMoment
namespace FourthKernel.Moments.Large58
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide Pure58 FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 60000000 in
theorem weighted_word:weightedPopulation 28 254746593 (answerWord steps 58 254746593)=23995743761253352:=by
  have assemble (x:ℕ) (v0:stripeSum 28 254746593 x 0 4=943887816) (v4:stripeSum 28 254746593 x 4 4=15102653984) (v8:stripeSum 28 254746593 x 8 4=241639811072) (v12:stripeSum 28 254746593 x 12 4=3866381193216) (v16:stripeSum 28 254746593 x 16 4=61923073589248) (v20:stripeSum 28 254746593 x 20 4=991953661460480) (v24:stripeSum 28 254746593 x 24 4=22937742958657536):weightedPopulation 28 254746593 x=23995743761253352:=by
    rw [weighted_stripes]
    rw [stripe_append 28 254746593 x 0 4 24]
    rw [stripe_append 28 254746593 x 4 4 20]
    rw [stripe_append 28 254746593 x 8 4 16]
    rw [stripe_append 28 254746593 x 12 4 12]
    rw [stripe_append 28 254746593 x 16 4 8]
    rw [stripe_append 28 254746593 x 20 4 4]
    rw [v0,v4,v8,v12,v16,v20,v24]
  exact assemble _ FourthKernel.Moments.PureStripe58.at0 FourthKernel.Moments.PureStripe58.at4 FourthKernel.Moments.PureStripe58.at8 FourthKernel.Moments.PureStripe58.at12 FourthKernel.Moments.PureStripe58.at16 FourthKernel.Moments.PureStripe58.at20 FourthKernel.Moments.PureStripe58.at24

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
theorem residue74:indexMoment 74=99242268231125506:=by
  have e:=pure_index_moment (r:=74) (b:=571043173) (k:=58) (h:=0) (K:=75) (E:=28) Pure58.base (by decide) steps
    254746593 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) PrimeFourthCover.tail58
  rw [show 571043173-Pure58.base 58=254746593 by decide +kernel,population.property,weighted_word] at e
  exact e
#print axioms residue74

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
theorem residue219:indexMoment 219=99242269121504165:=by
  have e:=pure_index_moment (r:=219) (b:=571043173) (k:=58) (h:=2) (K:=75) (E:=28) Pure58.base (by decide) steps
    254746593 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) PrimeFourthCover.tail58
  rw [show 571043173-Pure58.base 58=254746593 by decide +kernel,population.property,weighted_word] at e
  exact e
#print axioms residue219
end FourthKernel.Moments.Large58
