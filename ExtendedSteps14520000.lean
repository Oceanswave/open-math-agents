import ExtendedSteps13200000
import LockJumpTo14520000
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem certifiedSteps14520000:stepsFrom 18 14520000:=steps_join certifiedSteps13200000
  (steps_of_nesting (s:=cell13200000) (t:=cell14520000) (by decide) locked13200000 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel))
#print axioms certifiedSteps14520000
end MinkowskiSeparation.CenterGrowth
