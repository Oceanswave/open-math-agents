import DyadicStepTo10000000
import TenMillionFarey
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump MinkowskiSeparation.Bisection
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem stepsThrough11432464 : stepsFrom 18 11432464 :=
  steps_join certifiedSteps10000000 (steps_in_gap (s:=cell10000000) (I:=forcedIndexTenMillion)
    (by decide) locked10000000 (by decide +kernel) (by decide +kernel) (by decide +kernel))

#print axioms stepsThrough11432464
end MinkowskiSeparation.CenterGrowth
