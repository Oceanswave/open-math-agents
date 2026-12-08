import PureStripe60At0
import PureStripe60At2
import PureStripe60At4
import PureStripe60At6
import PureStripe60At8
import PureStripe60At10
import PureStripe60At12
import PureStripe60At14
import PureStripe60At16
import PureStripe60At18
import PureStripe60At20
import PureStripe60At22
import PureStripe60At24
import PureStripe60At26
import PureStripe60At28
import PureCase60
import CertifiedIndexMoment
namespace FourthKernel.Moments.Large60
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide Pure60 FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 60000000 in
theorem weighted_word:weightedPopulation 29 320933219 (answerWord steps 60 320933219)=40089797273742404:=by
  have assemble (x:ℕ) (v0:stripeSum 29 320933219 x 0 2=256699016) (v2:stripeSum 29 320933219 x 2 2=1026813884) (v4:stripeSum 29 320933219 x 4 2=4107232704) (v6:stripeSum 29 320933219 x 6 2=16428740672) (v8:stripeSum 29 320933219 x 8 2=65717042176) (v10:stripeSum 29 320933219 x 10 2=262861369344) (v12:stripeSum 29 320933219 x 12 2=1051454623744) (v14:stripeSum 29 320933219 x 14 2=4205998145536) (v16:stripeSum 29 320933219 x 16 2=16822303457280) (v18:stripeSum 29 320933219 x 18 2=67358128340992) (v20:stripeSum 29 320933219 x 20 2=268385173635072) (v22:stripeSum 29 320933219 x 22 2=1085053794779136) (v24:stripeSum 29 320933219 x 24 2=4316471895261184) (v26:stripeSum 29 320933219 x 26 2=20237837177716736) (v28:stripeSum 29 320933219 x 28 1=14092260949884928):weightedPopulation 29 320933219 x=40089797273742404:=by
    rw [weighted_stripes]
    rw [stripe_append 29 320933219 x 0 2 27]
    rw [stripe_append 29 320933219 x 2 2 25]
    rw [stripe_append 29 320933219 x 4 2 23]
    rw [stripe_append 29 320933219 x 6 2 21]
    rw [stripe_append 29 320933219 x 8 2 19]
    rw [stripe_append 29 320933219 x 10 2 17]
    rw [stripe_append 29 320933219 x 12 2 15]
    rw [stripe_append 29 320933219 x 14 2 13]
    rw [stripe_append 29 320933219 x 16 2 11]
    rw [stripe_append 29 320933219 x 18 2 9]
    rw [stripe_append 29 320933219 x 20 2 7]
    rw [stripe_append 29 320933219 x 22 2 5]
    rw [stripe_append 29 320933219 x 24 2 3]
    rw [stripe_append 29 320933219 x 26 2 1]
    rw [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28]
  exact assemble _ FourthKernel.Moments.PureStripe60.at0 FourthKernel.Moments.PureStripe60.at2 FourthKernel.Moments.PureStripe60.at4 FourthKernel.Moments.PureStripe60.at6 FourthKernel.Moments.PureStripe60.at8 FourthKernel.Moments.PureStripe60.at10 FourthKernel.Moments.PureStripe60.at12 FourthKernel.Moments.PureStripe60.at14 FourthKernel.Moments.PureStripe60.at16 FourthKernel.Moments.PureStripe60.at18 FourthKernel.Moments.PureStripe60.at20 FourthKernel.Moments.PureStripe60.at22 FourthKernel.Moments.PureStripe60.at24 FourthKernel.Moments.PureStripe60.at26 FourthKernel.Moments.PureStripe60.at28

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
theorem residue76:indexMoment 76=142668851035664417:=by
  have e:=pure_index_moment (r:=76) (b:=704950319) (k:=60) (h:=0) (K:=75) (E:=29) Pure60.base (by decide) steps
    320933219 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) PrimeFourthCover.tail60
  rw [show 704950319-Pure60.base 60=320933219 by decide +kernel,population.property,weighted_word] at e
  exact e
#print axioms residue76

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
theorem residue221:indexMoment 221=142668852103294738:=by
  have e:=pure_index_moment (r:=221) (b:=704950319) (k:=60) (h:=2) (K:=75) (E:=29) Pure60.base (by decide) steps
    320933219 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) PrimeFourthCover.tail60
  rw [show 704950319-Pure60.base 60=320933219 by decide +kernel,population.property,weighted_word] at e
  exact e
#print axioms residue221
end FourthKernel.Moments.Large60
