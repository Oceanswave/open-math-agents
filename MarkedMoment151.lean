import MarkedFast151High
import MarkedFast151A
import MarkedFast151B
import MarkedFast151C
import MarkedKnownPopulation
import Full151
namespace FourthKernel.Moments.MarkedRows
open PrimeFourthCover PrimeFourthWindows R151 FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 70000000 in
theorem residue151:indexMoment 151=11606351251264532:=by
  have eq:weightedPopulation 29 430987421 (marked 430987421 steps base 151)=81268727063357378:=by
    exact checked_six (k:=29) (masked_moment_size ..) (by decide) (by decide) (by decide) FourthKernel.Moments.FastMarked151.vHigh ((short_stripe_eq (k:=29) (j:=0) (by decide) (by decide) (by decide) (masked_moment_size ..)).symm.trans FourthKernel.Moments.FastMarked151.vA) ((short_stripe_eq (k:=29) (j:=2) (by decide) (by decide) (by decide) (masked_moment_size ..)).symm.trans FourthKernel.Moments.FastMarked151.vB) ((short_stripe_eq (k:=29) (j:=4) (by decide) (by decide) (by decide) (masked_moment_size ..)).symm.trans FourthKernel.Moments.FastMarked151.vC)
  have e:=marked_from_count 70 430985172 430987421 151 29 base (by decide) steps
    compatible_data safe_data wanted (by decide) (by decide) 93082930 R151.low (by rw [cardinal_for_moment 151 (by decide)];decide +kernel) (by decide)
  rw [eq] at e
  exact e
#print axioms residue151
end FourthKernel.Moments.MarkedRows
