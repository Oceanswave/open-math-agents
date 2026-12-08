import PureStripe55At0
import PureStripe55At4
import PureStripe55At8
import PureStripe55At12
import PureStripe55At16
import PureStripe55At20
import PureStripe55At24
import PureCase55
import CertifiedIndexMoment
namespace FourthKernel.Moments.Large55
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide Pure55 FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 60000000 in
theorem weighted_word:weightedPopulation 28 234001116 (answerWord steps 55 234001116)=22589295114870809:=by
  have assemble (x:ℕ) (v0:stripeSum 28 234001116 x 0 4=1028245017) (v4:stripeSum 28 234001116 x 4 4=16451877888) (v8:stripeSum 28 234001116 x 8 4=263229570560) (v12:stripeSum 28 234001116 x 12 4=4211558604800) (v16:stripeSum 28 234001116 x 16 4=67412738048000) (v20:stripeSum 28 234001116 x 20 4=1094619772223488) (v24:stripeSum 28 234001116 x 24 4=21422770336301056):weightedPopulation 28 234001116 x=22589295114870809:=by
    rw [weighted_stripes]
    rw [stripe_append 28 234001116 x 0 4 24]
    rw [stripe_append 28 234001116 x 4 4 20]
    rw [stripe_append 28 234001116 x 8 4 16]
    rw [stripe_append 28 234001116 x 12 4 12]
    rw [stripe_append 28 234001116 x 16 4 8]
    rw [stripe_append 28 234001116 x 20 4 4]
    rw [v0,v4,v8,v12,v16,v20,v24]
  exact assemble _ FourthKernel.Moments.PureStripe55.at0 FourthKernel.Moments.PureStripe55.at4 FourthKernel.Moments.PureStripe55.at8 FourthKernel.Moments.PureStripe55.at12 FourthKernel.Moments.PureStripe55.at16 FourthKernel.Moments.PureStripe55.at20 FourthKernel.Moments.PureStripe55.at24

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
theorem residue71:indexMoment 71=56529618558397591:=by
  have e:=pure_index_moment (r:=71) (b:=473062584) (k:=55) (h:=0) (K:=75) (E:=28) Pure55.base (by decide) steps
    234001116 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) PrimeFourthCover.tail55
  rw [show 473062584-Pure55.base 55=234001116 by decide +kernel,population.property,weighted_word] at e
  exact e
#print axioms residue71

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
theorem residue216:indexMoment 216=56529619230323906:=by
  have e:=pure_index_moment (r:=216) (b:=473062584) (k:=55) (h:=2) (K:=75) (E:=28) Pure55.base (by decide) steps
    234001116 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) PrimeFourthCover.tail55
  rw [show 473062584-Pure55.base 55=234001116 by decide +kernel,population.property,weighted_word] at e
  exact e
#print axioms residue216
end FourthKernel.Moments.Large55
