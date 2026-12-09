import ExtendedSteps20000000
import FareyFrontier20000000
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump MinkowskiSeparation.Bisection
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem stepsThrough22865466 : stepsFrom 18 22865466 :=
  steps_join certifiedSteps20000000 (steps_in_gap (s:=cell20000000) (I:=forcedIndex20000000)
    (by decide) locked20000000 (by decide +kernel) (by decide +kernel) (by decide +kernel))

#print axioms stepsThrough22865466
end MinkowskiSeparation.CenterGrowth
