import ExtendedSteps12000000
import LockJumpTo13200000
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem certifiedSteps13200000:stepsFrom 18 13200000:=steps_join certifiedSteps12000000
  (steps_of_nesting (s:=cell12000000) (t:=cell13200000) (by decide) locked12000000 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel))
#print axioms certifiedSteps13200000
end MinkowskiSeparation.CenterGrowth
