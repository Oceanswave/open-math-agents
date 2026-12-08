import MarkedStripe146At0
import MarkedStripe146At4
import MarkedStripe146At8
import MarkedStripe146At12
import MarkedStripe146At16
import MarkedStripe146At20
import MarkedStripe146At24
import MarkedIndexMoment
import Full146
namespace FourthKernel.Moments.MarkedRows
open PrimeFourthCover PrimeFourthWindows R146 FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 70000000 in
theorem residue146:indexMoment 146=17298853665399793:=by
  have eq:weightedPopulation 28 257570548 (marked 257570548 steps base 146)=15872439804325085:=by
    have assemble (x:ℕ) (v0:stripeSum 28 257570548 x 0 4=538203997) (v4:stripeSum 28 257570548 x 4 4=8611423872) (v8:stripeSum 28 257570548 x 8 4=137780797184) (v12:stripeSum 28 257570548 x 12 4=2204450623488) (v16:stripeSum 28 257570548 x 16 4=35238378340352) (v20:stripeSum 28 257570548 x 20 4=556124797403136) (v24:stripeSum 28 257570548 x 24 4=15278725247533056):weightedPopulation 28 257570548 x=15872439804325085:=by
      rw [weighted_stripes]
      rw [stripe_append 28 257570548 x 0 4 24]
      rw [stripe_append 28 257570548 x 4 4 20]
      rw [stripe_append 28 257570548 x 8 4 16]
      rw [stripe_append 28 257570548 x 12 4 12]
      rw [stripe_append 28 257570548 x 16 4 8]
      rw [stripe_append 28 257570548 x 20 4 4]
      rw [v0,v4,v8,v12,v16,v20,v24]
    exact assemble _ FourthKernel.Moments.MarkedStripe146.at0 FourthKernel.Moments.MarkedStripe146.at4 FourthKernel.Moments.MarkedStripe146.at8 FourthKernel.Moments.MarkedStripe146.at12 FourthKernel.Moments.MarkedStripe146.at16 FourthKernel.Moments.MarkedStripe146.at20 FourthKernel.Moments.MarkedStripe146.at24
  have e:=marked_index_moment 65 257570536 257570548 146 28 base (by decide) steps
    compatible_data safe_data wanted (by decide) (by decide) values49 c49 (by decide)
  rw [eq] at e
  exact e
#print axioms residue146
end FourthKernel.Moments.MarkedRows
