import Full145
import WeightStripes
open PrimeFourthWide PrimeFourthWindows R145 FourthKernel.Moments
namespace FourthKernel.Moments.MarkedStripe145
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem at8:stripeSum 28 231592050 (marked 231592050 steps base 145) 8 4=122903148800:=by decide +kernel
#print axioms at8
end FourthKernel.Moments.MarkedStripe145
