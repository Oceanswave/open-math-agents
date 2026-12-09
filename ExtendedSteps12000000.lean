import ExtendedSteps11000000
import LockJumpTo12000000
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem certifiedSteps12000000:stepsFrom 18 12000000:=steps_join certifiedSteps11000000
  (steps_of_nesting (s:=cell11000000) (t:=cell12000000) (by decide) locked11000000 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel))
#print axioms certifiedSteps12000000
end MinkowskiSeparation.CenterGrowth
