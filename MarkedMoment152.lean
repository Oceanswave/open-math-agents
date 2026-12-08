import MarkedFast152High
import MarkedFast152A
import MarkedFast152B
import MarkedFast152C
import MarkedKnownPopulation
import Full152
namespace FourthKernel.Moments.MarkedRows
open PrimeFourthCover PrimeFourthWindows R152 FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 70000000 in
theorem residue152:indexMoment 152=22218388989456:=by
  have eq:weightedPopulation 29 395077637 (marked 395077637 steps base 152)=78020951042223610:=by
    exact checked_six (k:=29) (masked_moment_size ..) (by decide) (by decide) (by decide) FourthKernel.Moments.FastMarked152.vHigh FourthKernel.Moments.FastMarked152.vA FourthKernel.Moments.FastMarked152.vB FourthKernel.Moments.FastMarked152.vC
  have e:=marked_from_count 71 395072441 395077637 152 29 base (by decide) steps
    compatible_data safe_data wanted (by decide) (by decide) 3034126 R152.low (by rw [cardinal_for_moment 152 (by decide)];decide +kernel) (by decide)
  rw [eq] at e
  exact e
#print axioms residue152
end FourthKernel.Moments.MarkedRows
