import DyadicStepTo10000000
import LockJumpTo11000000
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem certifiedSteps11000000:stepsFrom 18 11000000:=steps_join certifiedSteps10000000
  (steps_of_nesting (s:=cell10000000) (t:=cell11000000) (by decide) locked10000000 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel))
#print axioms certifiedSteps11000000
end MinkowskiSeparation.CenterGrowth
