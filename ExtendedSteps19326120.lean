import ExtendedSteps17569200
import LockJumpTo19326120
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem certifiedSteps19326120:stepsFrom 18 19326120:=steps_join certifiedSteps17569200
  (steps_of_nesting (s:=cell17569200) (t:=cell19326120) (by decide) locked17569200 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel))
#print axioms certifiedSteps19326120
end MinkowskiSeparation.CenterGrowth
