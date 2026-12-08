import PureStripe61At0
import PureStripe61At2
import PureStripe61At4
import PureStripe61At6
import PureStripe61At8
import PureStripe61At10
import PureStripe61At12
import PureStripe61At14
import PureStripe61At16
import PureStripe61At18
import PureStripe61At20
import PureStripe61At22
import PureStripe61At24
import PureStripe61At26
import PureStripe61At28
import PureCase61
import CertifiedIndexMoment
namespace FourthKernel.Moments.Large61
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide Pure61 FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 60000000 in
theorem weighted_word:weightedPopulation 29 357542281 (answerWord steps 61 357542281)=50844531482837537:=by
  have assemble (x:ℕ) (v0:stripeSum 29 357542281 x 0 2=295763713) (v2:stripeSum 29 357542281 x 2 2=1183051088) (v4:stripeSum 29 357542281 x 4 2=4732229456) (v6:stripeSum 29 357542281 x 6 2=18928610944) (v8:stripeSum 29 357542281 x 8 2=75714399232) (v10:stripeSum 29 357542281 x 10 2=302862980096) (v12:stripeSum 29 357542281 x 12 2=1211450241024) (v14:stripeSum 29 357542281 x 14 2=4845518684160) (v16:stripeSum 29 357542281 x 16 2=19386387267584) (v18:stripeSum 29 357542281 x 18 2=77615357493248) (v20:stripeSum 29 357542281 x 20 2=309885193420800) (v22:stripeSum 29 357542281 x 22 2=1233961510502400) (v24:stripeSum 29 357542281 x 24 2=4900664555601920) (v26:stripeSum 29 357542281 x 26 2=20377126591004672) (v28:stripeSum 29 357542281 x 28 1=23919431201587200):weightedPopulation 29 357542281 x=50844531482837537:=by
    rw [weighted_stripes]
    rw [stripe_append 29 357542281 x 0 2 27]
    rw [stripe_append 29 357542281 x 2 2 25]
    rw [stripe_append 29 357542281 x 4 2 23]
    rw [stripe_append 29 357542281 x 6 2 21]
    rw [stripe_append 29 357542281 x 8 2 19]
    rw [stripe_append 29 357542281 x 10 2 17]
    rw [stripe_append 29 357542281 x 12 2 15]
    rw [stripe_append 29 357542281 x 14 2 13]
    rw [stripe_append 29 357542281 x 16 2 11]
    rw [stripe_append 29 357542281 x 18 2 9]
    rw [stripe_append 29 357542281 x 20 2 7]
    rw [stripe_append 29 357542281 x 22 2 5]
    rw [stripe_append 29 357542281 x 24 2 3]
    rw [stripe_append 29 357542281 x 26 2 1]
    rw [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28]
  exact assemble _ FourthKernel.Moments.PureStripe61.at0 FourthKernel.Moments.PureStripe61.at2 FourthKernel.Moments.PureStripe61.at4 FourthKernel.Moments.PureStripe61.at6 FourthKernel.Moments.PureStripe61.at8 FourthKernel.Moments.PureStripe61.at10 FourthKernel.Moments.PureStripe61.at12 FourthKernel.Moments.PureStripe61.at14 FourthKernel.Moments.PureStripe61.at16 FourthKernel.Moments.PureStripe61.at18 FourthKernel.Moments.PureStripe61.at20 FourthKernel.Moments.PureStripe61.at22 FourthKernel.Moments.PureStripe61.at24 FourthKernel.Moments.PureStripe61.at26 FourthKernel.Moments.PureStripe61.at28

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
theorem residue77:indexMoment 77=170370946560138344:=by
  have e:=pure_index_moment (r:=77) (b:=780538347) (k:=61) (h:=0) (K:=75) (E:=29) Pure61.base (by decide) steps
    357542281 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) PrimeFourthCover.tail61
  rw [show 780538347-Pure61.base 61=357542281 by decide +kernel,population.property,weighted_word] at e
  exact e
#print axioms residue77

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
theorem residue222:indexMoment 222=170370947726863489:=by
  have e:=pure_index_moment (r:=222) (b:=780538347) (k:=61) (h:=2) (K:=75) (E:=29) Pure61.base (by decide) steps
    357542281 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) PrimeFourthCover.tail61
  rw [show 780538347-Pure61.base 61=357542281 by decide +kernel,population.property,weighted_word] at e
  exact e
#print axioms residue222
end FourthKernel.Moments.Large61
