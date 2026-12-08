import PureStripe54At0
import PureStripe54At4
import PureStripe54At8
import PureStripe54At12
import PureStripe54At16
import PureStripe54At20
import PureStripe54At24
import PureCase54
import CertifiedIndexMoment
namespace FourthKernel.Moments.Large54
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide Pure54 FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 60000000 in
theorem weighted_word:weightedPopulation 28 214399205 (answerWord steps 54 214399205)=18976842162777439:=by
  have assemble (x:ℕ) (v0:stripeSum 28 214399205 x 0 4=943377359) (v4:stripeSum 28 214399205 x 4 4=15094058384) (v8:stripeSum 28 214399205 x 8 4=241505059840) (v12:stripeSum 28 214399205 x 12 4=3863914188800) (v16:stripeSum 28 214399205 x 16 4=61784585928704) (v20:stripeSum 28 214399205 x 20 4=988401256890368) (v24:stripeSum 28 214399205 x 24 4=17922534863273984):weightedPopulation 28 214399205 x=18976842162777439:=by
    rw [weighted_stripes]
    rw [stripe_append 28 214399205 x 0 4 24]
    rw [stripe_append 28 214399205 x 4 4 20]
    rw [stripe_append 28 214399205 x 8 4 16]
    rw [stripe_append 28 214399205 x 12 4 12]
    rw [stripe_append 28 214399205 x 16 4 8]
    rw [stripe_append 28 214399205 x 20 4 4]
    rw [v0,v4,v8,v12,v16,v20,v24]
  exact assemble _ FourthKernel.Moments.PureStripe54.at0 FourthKernel.Moments.PureStripe54.at4 FourthKernel.Moments.PureStripe54.at8 FourthKernel.Moments.PureStripe54.at12 FourthKernel.Moments.PureStripe54.at16 FourthKernel.Moments.PureStripe54.at20 FourthKernel.Moments.PureStripe54.at24

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
theorem residue70:indexMoment 70=46654884497561031:=by
  have e:=pure_index_moment (r:=70) (b:=430987421) (k:=54) (h:=0) (K:=75) (E:=28) Pure54.base (by decide) steps
    214399205 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) PrimeFourthCover.tail54
  rw [show 430987421-Pure54.base 54=214399205 by decide +kernel,population.property,weighted_word] at e
  exact e
#print axioms residue70

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
theorem residue215:indexMoment 215=46654885107967694:=by
  have e:=pure_index_moment (r:=215) (b:=430987421) (k:=54) (h:=2) (K:=75) (E:=28) Pure54.base (by decide) steps
    214399205 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) PrimeFourthCover.tail54
  rw [show 430987421-Pure54.base 54=214399205 by decide +kernel,population.property,weighted_word] at e
  exact e
#print axioms residue215
end FourthKernel.Moments.Large54
