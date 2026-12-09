import ExtendedSteps14520000
import LockJumpTo15972000
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem certifiedSteps15972000:stepsFrom 18 15972000:=steps_join certifiedSteps14520000
  (steps_of_nesting (s:=cell14520000) (t:=cell15972000) (by decide) locked14520000 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel))
#print axioms certifiedSteps15972000
end MinkowskiSeparation.CenterGrowth
