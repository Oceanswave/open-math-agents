import ExtendedSteps19326120
import LockJumpTo20000000
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem certifiedSteps20000000:stepsFrom 18 20000000:=steps_join certifiedSteps19326120
  (steps_of_nesting (s:=cell19326120) (t:=cell20000000) (by decide) locked19326120 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel))
#print axioms certifiedSteps20000000
end MinkowskiSeparation.CenterGrowth
