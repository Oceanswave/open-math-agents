import MarkedStripe148At0
import MarkedStripe148At2
import MarkedStripe148At4
import MarkedStripe148At6
import MarkedStripe148At8
import MarkedStripe148At10
import MarkedStripe148At12
import MarkedStripe148At14
import MarkedStripe148At16
import MarkedStripe148At18
import MarkedStripe148At20
import MarkedStripe148At22
import MarkedStripe148At24
import MarkedStripe148At26
import MarkedStripe148At28
import MarkedIndexMoment
import Full148
namespace FourthKernel.Moments.MarkedRows
open PrimeFourthCover PrimeFourthWindows R148 FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 70000000 in
theorem residue148:indexMoment 148=25894724744030801:=by
  have eq:weightedPopulation 29 315005126 (marked 315005126 steps base 148)=23719389801604574:=by
    have assemble (x:ℕ) (v0:stripeSum 29 315005126 x 0 2=131559318) (v2:stripeSum 29 315005126 x 2 2=526242552) (v4:stripeSum 29 315005126 x 4 2=2104991824) (v6:stripeSum 29 315005126 x 6 2=8419746048) (v8:stripeSum 29 315005126 x 8 2=33678675456) (v10:stripeSum 29 315005126 x 10 2=134716204032) (v12:stripeSum 29 315005126 x 12 2=538878521344) (v14:stripeSum 29 315005126 x 14 2=2155317837824) (v16:stripeSum 29 315005126 x 16 2=8620031737856) (v18:stripeSum 29 315005126 x 18 2=34447910502400) (v20:stripeSum 29 315005126 x 20 2=138627245932544) (v22:stripeSum 29 315005126 x 22 2=549805357006848) (v24:stripeSum 29 315005126 x 24 2=2220943745220608) (v26:stripeSum 29 315005126 x 26 2=8263121135206400) (v28:stripeSum 29 315005126 x 28 1=12500950602219520):weightedPopulation 29 315005126 x=23719389801604574:=by
      rw [weighted_stripes]
      rw [stripe_append 29 315005126 x 0 2 27]
      rw [stripe_append 29 315005126 x 2 2 25]
      rw [stripe_append 29 315005126 x 4 2 23]
      rw [stripe_append 29 315005126 x 6 2 21]
      rw [stripe_append 29 315005126 x 8 2 19]
      rw [stripe_append 29 315005126 x 10 2 17]
      rw [stripe_append 29 315005126 x 12 2 15]
      rw [stripe_append 29 315005126 x 14 2 13]
      rw [stripe_append 29 315005126 x 16 2 11]
      rw [stripe_append 29 315005126 x 18 2 9]
      rw [stripe_append 29 315005126 x 20 2 7]
      rw [stripe_append 29 315005126 x 22 2 5]
      rw [stripe_append 29 315005126 x 24 2 3]
      rw [stripe_append 29 315005126 x 26 2 1]
      rw [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28]
    exact assemble _ FourthKernel.Moments.MarkedStripe148.at0 FourthKernel.Moments.MarkedStripe148.at2 FourthKernel.Moments.MarkedStripe148.at4 FourthKernel.Moments.MarkedStripe148.at6 FourthKernel.Moments.MarkedStripe148.at8 FourthKernel.Moments.MarkedStripe148.at10 FourthKernel.Moments.MarkedStripe148.at12 FourthKernel.Moments.MarkedStripe148.at14 FourthKernel.Moments.MarkedStripe148.at16 FourthKernel.Moments.MarkedStripe148.at18 FourthKernel.Moments.MarkedStripe148.at20 FourthKernel.Moments.MarkedStripe148.at22 FourthKernel.Moments.MarkedStripe148.at24 FourthKernel.Moments.MarkedStripe148.at26 FourthKernel.Moments.MarkedStripe148.at28
  have e:=marked_index_moment 67 315004934 315005126 148 29 base (by decide) steps
    compatible_data safe_data wanted (by decide) (by decide) values51 c51 (by decide)
  rw [eq] at e
  exact e
#print axioms residue148
end FourthKernel.Moments.MarkedRows
