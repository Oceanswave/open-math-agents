import MarkedStripe145At0
import MarkedStripe145At4
import MarkedStripe145At8
import MarkedStripe145At12
import MarkedStripe145At16
import MarkedStripe145At20
import MarkedStripe145At24
import MarkedIndexMoment
import Full145
namespace FourthKernel.Moments.MarkedRows
open PrimeFourthCover PrimeFourthWindows R145 FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 70000000 in
theorem residue145:indexMoment 145=14072694810961937:=by
  have eq:weightedPopulation 28 231592050 (marked 231592050 steps base 145)=12744743884843288:=by
    have assemble (x:ℕ) (v0:stripeSum 28 231592050 x 0 4=480096664) (v4:stripeSum 28 231592050 x 4 4=7681175168) (v8:stripeSum 28 231592050 x 8 4=122903148800) (v12:stripeSum 28 231592050 x 12 4=1966465814528) (v16:stripeSum 28 231592050 x 16 4=31493372444672) (v20:stripeSum 28 231592050 x 20 4=504648627650560) (v24:stripeSum 28 231592050 x 24 4=12206504354512896):weightedPopulation 28 231592050 x=12744743884843288:=by
      rw [weighted_stripes]
      rw [stripe_append 28 231592050 x 0 4 24]
      rw [stripe_append 28 231592050 x 4 4 20]
      rw [stripe_append 28 231592050 x 8 4 16]
      rw [stripe_append 28 231592050 x 12 4 12]
      rw [stripe_append 28 231592050 x 16 4 8]
      rw [stripe_append 28 231592050 x 20 4 4]
      rw [v0,v4,v8,v12,v16,v20,v24]
    exact assemble _ FourthKernel.Moments.MarkedStripe145.at0 FourthKernel.Moments.MarkedStripe145.at4 FourthKernel.Moments.MarkedStripe145.at8 FourthKernel.Moments.MarkedStripe145.at12 FourthKernel.Moments.MarkedStripe145.at16 FourthKernel.Moments.MarkedStripe145.at20 FourthKernel.Moments.MarkedStripe145.at24
  have e:=marked_index_moment 64 231592048 231592050 145 28 base (by decide) steps
    compatible_data safe_data wanted (by decide) (by decide) values48 c48 (by decide)
  rw [eq] at e
  exact e
#print axioms residue145
end FourthKernel.Moments.MarkedRows
