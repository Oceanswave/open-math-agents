import PureStripe57At0
import PureStripe57At4
import PureStripe57At8
import PureStripe57At12
import PureStripe57At16
import PureStripe57At20
import PureStripe57At24
import PureCase57
import CertifiedIndexMoment
namespace FourthKernel.Moments.Large57
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide Pure57 FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 60000000 in
theorem weighted_word:weightedPopulation 28 219658111 (answerWord steps 57 219658111)=17246724636746778:=by
  have assemble (x:ℕ) (v0:stripeSum 28 219658111 x 0 4=775909338) (v4:stripeSum 28 219658111 x 4 4=12414560832) (v8:stripeSum 28 219658111 x 8 4=198627351040) (v12:stripeSum 28 219658111 x 12 4=3178037686272) (v16:stripeSum 28 219658111 x 16 4=50802194448384) (v20:stripeSum 28 219658111 x 20 4=825265829707776) (v24:stripeSum 28 219658111 x 24 4=16367266757083136):weightedPopulation 28 219658111 x=17246724636746778:=by
    rw [weighted_stripes]
    rw [stripe_append 28 219658111 x 0 4 24]
    rw [stripe_append 28 219658111 x 4 4 20]
    rw [stripe_append 28 219658111 x 8 4 16]
    rw [stripe_append 28 219658111 x 12 4 12]
    rw [stripe_append 28 219658111 x 16 4 8]
    rw [stripe_append 28 219658111 x 20 4 4]
    rw [v0,v4,v8,v12,v16,v20,v24]
  exact assemble _ FourthKernel.Moments.PureStripe57.at0 FourthKernel.Moments.PureStripe57.at4 FourthKernel.Moments.PureStripe57.at8 FourthKernel.Moments.PureStripe57.at12 FourthKernel.Moments.PureStripe57.at16 FourthKernel.Moments.PureStripe57.at20 FourthKernel.Moments.PureStripe57.at24

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
theorem residue73:indexMoment 73=82452921186364094:=by
  have e:=pure_index_moment (r:=73) (b:=509228658) (k:=57) (h:=0) (K:=75) (E:=28) Pure57.base (by decide) steps
    219658111 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) PrimeFourthCover.tail57
  rw [show 509228658-Pure57.base 57=219658111 by decide +kernel,population.property,weighted_word] at e
  exact e
#print axioms residue73

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
theorem residue218:indexMoment 218=82452921997913165:=by
  have e:=pure_index_moment (r:=218) (b:=509228658) (k:=57) (h:=2) (K:=75) (E:=28) Pure57.base (by decide) steps
    219658111 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) PrimeFourthCover.tail57
  rw [show 509228658-Pure57.base 57=219658111 by decide +kernel,population.property,weighted_word] at e
  exact e
#print axioms residue218
end FourthKernel.Moments.Large57
