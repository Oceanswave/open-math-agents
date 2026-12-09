import ExtendedSteps15972000
import LockJumpTo17569200
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem certifiedSteps17569200:stepsFrom 18 17569200:=steps_join certifiedSteps15972000
  (steps_of_nesting (s:=cell15972000) (t:=cell17569200) (by decide) locked15972000 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel))
#print axioms certifiedSteps17569200
end MinkowskiSeparation.CenterGrowth
