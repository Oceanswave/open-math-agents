import MarkedFast150High
import MarkedFast150A
import MarkedFast150B
import MarkedFast150C
import MarkedIndexMoment
import Full150
namespace FourthKernel.Moments.MarkedRows
open PrimeFourthCover PrimeFourthWindows R150 FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 70000000 in
theorem residue150:indexMoment 150=34166157089648765:=by
  have eq:weightedPopulation 29 390996067 (marked 390996067 steps base 150)=42272804919587446:=by
    exact checked_six (masked_moment_size ..) (by decide) (by decide) (by decide) FourthKernel.Moments.FastMarked150.vHigh ((short_stripe_eq (k:=29) (j:=0) (by decide) (by decide) (by decide) (masked_moment_size ..)).symm.trans FourthKernel.Moments.FastMarked150.vA) ((short_stripe_eq (k:=29) (j:=2) (by decide) (by decide) (by decide) (masked_moment_size ..)).symm.trans FourthKernel.Moments.FastMarked150.vB) ((short_stripe_eq (k:=29) (j:=4) (by decide) (by decide) (by decide) (masked_moment_size ..)).symm.trans FourthKernel.Moments.FastMarked150.vC)
  have e:=marked_index_moment 69 390994984 390996067 150 29 base (by decide) steps
    compatible_data safe_data wanted (by decide) (by decide) values53 c53 (by decide)
  rw [eq] at e
  exact e
#print axioms residue150
end FourthKernel.Moments.MarkedRows
