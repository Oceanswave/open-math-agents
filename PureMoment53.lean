import PureStripe53At0
import PureStripe53At4
import PureStripe53At8
import PureStripe53At12
import PureStripe53At16
import PureStripe53At20
import PureStripe53At24
import PureCase53
import CertifiedIndexMoment
namespace FourthKernel.Moments.Large53
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide Pure53 FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 60000000 in
theorem weighted_word:weightedPopulation 28 196224994 (answerWord steps 53 196224994)=15805448222398172:=by
  have assemble (x:ℕ) (v0:stripeSum 28 196224994 x 0 4=855187420) (v4:stripeSum 28 196224994 x 4 4=13683155968) (v8:stripeSum 28 196224994 x 8 4=218927424256) (v12:stripeSum 28 196224994 x 12 4=3502950445056) (v16:stripeSum 28 196224994 x 16 4=56074463674368) (v20:stripeSum 28 196224994 x 20 4=890433619099648) (v24:stripeSum 28 196224994 x 24 4=14855203723411456):weightedPopulation 28 196224994 x=15805448222398172:=by
    rw [weighted_stripes]
    rw [stripe_append 28 196224994 x 0 4 24]
    rw [stripe_append 28 196224994 x 4 4 20]
    rw [stripe_append 28 196224994 x 8 4 16]
    rw [stripe_append 28 196224994 x 12 4 12]
    rw [stripe_append 28 196224994 x 16 4 8]
    rw [stripe_append 28 196224994 x 20 4 4]
    rw [v0,v4,v8,v12,v16,v20,v24]
  exact assemble _ FourthKernel.Moments.PureStripe53.at0 FourthKernel.Moments.PureStripe53.at4 FourthKernel.Moments.PureStripe53.at8 FourthKernel.Moments.PureStripe53.at12 FourthKernel.Moments.PureStripe53.at16 FourthKernel.Moments.PureStripe53.at20 FourthKernel.Moments.PureStripe53.at24

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
theorem residue69:indexMoment 69=38424525213037717:=by
  have e:=pure_index_moment (r:=69) (b:=390996067) (k:=53) (h:=0) (K:=75) (E:=28) Pure53.base (by decide) steps
    196224994 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) PrimeFourthCover.tail53
  rw [show 390996067-Pure53.base 53=196224994 by decide +kernel,population.property,weighted_word] at e
  exact e
#print axioms residue69

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
theorem residue214:indexMoment 214=38424525766977624:=by
  have e:=pure_index_moment (r:=214) (b:=390996067) (k:=53) (h:=2) (K:=75) (E:=28) Pure53.base (by decide) steps
    196224994 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) PrimeFourthCover.tail53
  rw [show 390996067-Pure53.base 53=196224994 by decide +kernel,population.property,weighted_word] at e
  exact e
#print axioms residue214
end FourthKernel.Moments.Large53
