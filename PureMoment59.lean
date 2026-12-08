import PureStripe59At0
import PureStripe59At4
import PureStripe59At8
import PureStripe59At12
import PureStripe59At16
import PureStripe59At20
import PureStripe59At24
import PureStripe59At28
import PureCase59
import CertifiedIndexMoment
namespace FourthKernel.Moments.Large59
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide Pure59 FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 60000000 in
theorem weighted_word:weightedPopulation 29 288735560 (answerWord steps 59 288735560)=31603318647069390:=by
  have assemble (x:ℕ) (v0:stripeSum 29 288735560 x 0 4=1109416462) (v4:stripeSum 29 288735560 x 4 4=17750655936) (v8:stripeSum 29 288735560 x 8 4=284006837504) (v12:stripeSum 29 288735560 x 12 4=4544085774336) (v16:stripeSum 29 288735560 x 16 4=72678864715776) (v20:stripeSum 29 288735560 x 20 4=1163369937633280) (v24:stripeSum 29 288735560 x 24 4=24913155217948672) (v28:stripeSum 29 288735560 x 28 1=5449267674087424):weightedPopulation 29 288735560 x=31603318647069390:=by
    rw [weighted_stripes]
    rw [stripe_append 29 288735560 x 0 4 25]
    rw [stripe_append 29 288735560 x 4 4 21]
    rw [stripe_append 29 288735560 x 8 4 17]
    rw [stripe_append 29 288735560 x 12 4 13]
    rw [stripe_append 29 288735560 x 16 4 9]
    rw [stripe_append 29 288735560 x 20 4 5]
    rw [stripe_append 29 288735560 x 24 4 1]
    rw [v0,v4,v8,v12,v16,v20,v24,v28]
  exact assemble _ FourthKernel.Moments.PureStripe59.at0 FourthKernel.Moments.PureStripe59.at4 FourthKernel.Moments.PureStripe59.at8 FourthKernel.Moments.PureStripe59.at12 FourthKernel.Moments.PureStripe59.at16 FourthKernel.Moments.PureStripe59.at20 FourthKernel.Moments.PureStripe59.at24 FourthKernel.Moments.PureStripe59.at28

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
theorem residue75:indexMoment 75=119150042002114630:=by
  have e:=pure_index_moment (r:=75) (b:=635740685) (k:=59) (h:=0) (K:=75) (E:=29) Pure59.base (by decide) steps
    288735560 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) PrimeFourthCover.tail59
  rw [show 635740685-Pure59.base 59=288735560 by decide +kernel,population.property,weighted_word] at e
  exact e
#print axioms residue75

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
theorem residue220:indexMoment 220=119150042977751677:=by
  have e:=pure_index_moment (r:=220) (b:=635740685) (k:=59) (h:=2) (K:=75) (E:=29) Pure59.base (by decide) steps
    288735560 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) PrimeFourthCover.tail59
  rw [show 635740685-Pure59.base 59=288735560 by decide +kernel,population.property,weighted_word] at e
  exact e
#print axioms residue220
end FourthKernel.Moments.Large59
