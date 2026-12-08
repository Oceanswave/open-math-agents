import MarkedStripe147At0
import MarkedStripe147At4
import MarkedStripe147At8
import MarkedStripe147At12
import MarkedStripe147At16
import MarkedStripe147At20
import MarkedStripe147At24
import MarkedStripe147At28
import MarkedIndexMoment
import Full147
namespace FourthKernel.Moments.MarkedRows
open PrimeFourthCover PrimeFourthWindows R147 FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 70000000 in
theorem residue147:indexMoment 147=21196273713090780:=by
  have eq:weightedPopulation 29 284296581 (marked 284296581 steps base 147)=19215999128905710:=by
    have assemble (x:ℕ) (v0:stripeSum 29 284296581 x 0 4=589570686) (v4:stripeSum 29 284296581 x 4 4=9433092720) (v8:stripeSum 29 284296581 x 8 4=150927471360) (v12:stripeSum 29 284296581 x 12 4=2415156789248) (v16:stripeSum 29 284296581 x 16 4=38663609450496) (v20:stripeSum 29 284296581 x 20 4=634662157287424) (v24:stripeSum 29 284296581 x 24 4=14282408933195776) (v28:stripeSum 29 284296581 x 28 1=4257688322048000):weightedPopulation 29 284296581 x=19215999128905710:=by
      rw [weighted_stripes]
      rw [stripe_append 29 284296581 x 0 4 25]
      rw [stripe_append 29 284296581 x 4 4 21]
      rw [stripe_append 29 284296581 x 8 4 17]
      rw [stripe_append 29 284296581 x 12 4 13]
      rw [stripe_append 29 284296581 x 16 4 9]
      rw [stripe_append 29 284296581 x 20 4 5]
      rw [stripe_append 29 284296581 x 24 4 1]
      rw [v0,v4,v8,v12,v16,v20,v24,v28]
    exact assemble _ FourthKernel.Moments.MarkedStripe147.at0 FourthKernel.Moments.MarkedStripe147.at4 FourthKernel.Moments.MarkedStripe147.at8 FourthKernel.Moments.MarkedStripe147.at12 FourthKernel.Moments.MarkedStripe147.at16 FourthKernel.Moments.MarkedStripe147.at20 FourthKernel.Moments.MarkedStripe147.at24 FourthKernel.Moments.MarkedStripe147.at28
  have e:=marked_index_moment 66 284296508 284296581 147 29 base (by decide) steps
    compatible_data safe_data wanted (by decide) (by decide) values50 c50 (by decide)
  rw [eq] at e
  exact e
#print axioms residue147
end FourthKernel.Moments.MarkedRows
