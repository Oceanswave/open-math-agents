import PureCase60
import WeightStripes
open Pure60 PrimeFourthWide PrimeFourthUniversal FourthKernel.Moments
namespace FourthKernel.Moments.PureStripe60
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem at10:stripeSum 29 320933219 (answerWord steps 60 320933219) 10 2=262861369344:=by decide +kernel
#print axioms at10
end FourthKernel.Moments.PureStripe60
