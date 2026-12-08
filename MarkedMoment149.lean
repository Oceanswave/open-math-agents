import MarkedStripe149At0
import MarkedStripe149At2
import MarkedStripe149At4
import MarkedStripe149At6
import MarkedStripe149At8
import MarkedStripe149At10
import MarkedStripe149At12
import MarkedStripe149At14
import MarkedStripe149At16
import MarkedStripe149At18
import MarkedStripe149At20
import MarkedStripe149At22
import MarkedStripe149At24
import MarkedStripe149At26
import MarkedStripe149At28
import MarkedIndexMoment
import Full149
namespace FourthKernel.Moments.MarkedRows
open PrimeFourthCover PrimeFourthWindows R149 FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 70000000 in
theorem residue149:indexMoment 149=31354795329396273:=by
  have eq:weightedPopulation 29 352017101 (marked 352017101 steps base 149)=30603224192817277:=by
    have assemble (x:ℕ) (v0:stripeSum 29 352017101 x 0 2=154270461) (v2:stripeSum 29 352017101 x 2 2=617081968) (v4:stripeSum 29 352017101 x 4 2=2468323280) (v6:stripeSum 29 352017101 x 6 2=9873530688) (v8:stripeSum 29 352017101 x 8 2=39496323584) (v10:stripeSum 29 352017101 x 10 2=157974913024) (v12:stripeSum 29 352017101 x 12 2=631863230464) (v14:stripeSum 29 352017101 x 14 2=2527407194112) (v16:stripeSum 29 352017101 x 16 2=10111088197632) (v18:stripeSum 29 352017101 x 18 2=40419453566976) (v20:stripeSum 29 352017101 x 20 2=162669319421952) (v22:stripeSum 29 352017101 x 22 2=667025433165824) (v24:stripeSum 29 352017101 x 24 2=2524161809317888) (v26:stripeSum 29 352017101 x 26 2=4777318228688896) (v28:stripeSum 29 352017101 x 28 1=22418149005590528):weightedPopulation 29 352017101 x=30603224192817277:=by
      rw [weighted_stripes]
      rw [stripe_append 29 352017101 x 0 2 27]
      rw [stripe_append 29 352017101 x 2 2 25]
      rw [stripe_append 29 352017101 x 4 2 23]
      rw [stripe_append 29 352017101 x 6 2 21]
      rw [stripe_append 29 352017101 x 8 2 19]
      rw [stripe_append 29 352017101 x 10 2 17]
      rw [stripe_append 29 352017101 x 12 2 15]
      rw [stripe_append 29 352017101 x 14 2 13]
      rw [stripe_append 29 352017101 x 16 2 11]
      rw [stripe_append 29 352017101 x 18 2 9]
      rw [stripe_append 29 352017101 x 20 2 7]
      rw [stripe_append 29 352017101 x 22 2 5]
      rw [stripe_append 29 352017101 x 24 2 3]
      rw [stripe_append 29 352017101 x 26 2 1]
      rw [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28]
    exact assemble _ FourthKernel.Moments.MarkedStripe149.at0 FourthKernel.Moments.MarkedStripe149.at2 FourthKernel.Moments.MarkedStripe149.at4 FourthKernel.Moments.MarkedStripe149.at6 FourthKernel.Moments.MarkedStripe149.at8 FourthKernel.Moments.MarkedStripe149.at10 FourthKernel.Moments.MarkedStripe149.at12 FourthKernel.Moments.MarkedStripe149.at14 FourthKernel.Moments.MarkedStripe149.at16 FourthKernel.Moments.MarkedStripe149.at18 FourthKernel.Moments.MarkedStripe149.at20 FourthKernel.Moments.MarkedStripe149.at22 FourthKernel.Moments.MarkedStripe149.at24 FourthKernel.Moments.MarkedStripe149.at26 FourthKernel.Moments.MarkedStripe149.at28
  have e:=marked_index_moment 68 352016561 352017101 149 29 base (by decide) steps
    compatible_data safe_data wanted (by decide) (by decide) values52 c52 (by decide)
  rw [eq] at e
  exact e
#print axioms residue149
end FourthKernel.Moments.MarkedRows
