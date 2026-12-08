import DyadicStepTo1407448
import LockJumpTo3993000
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem piece1548192 : stepsFrom 1407448 1548192 :=
  steps_of_nesting (s:=cell1407448) (t:=cell1548192) (by decide) locked1407448 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps1548192 : stepsFrom 18 1548192 := steps_join certifiedSteps1407448 piece1548192

private theorem piece1703011 : stepsFrom 1548192 1703011 :=
  steps_of_nesting (s:=cell1548192) (t:=cell1703011) (by decide) locked1548192 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps1703011 : stepsFrom 18 1703011 := steps_join certifiedSteps1548192 piece1703011

private theorem piece1873312 : stepsFrom 1703011 1873312 :=
  steps_of_nesting (s:=cell1703011) (t:=cell1873312) (by decide) locked1703011 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps1873312 : stepsFrom 18 1873312 := steps_join certifiedSteps1703011 piece1873312

private theorem piece2000005 : stepsFrom 1873312 2000005 :=
  steps_of_nesting (s:=cell1873312) (t:=cell2000005) (by decide) locked1873312 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps2000005 : stepsFrom 18 2000005 := steps_join certifiedSteps1873312 piece2000005

private theorem piece2200005 : stepsFrom 2000005 2200005 :=
  steps_of_nesting (s:=cell2000005) (t:=cell2200005) (by decide) locked2000005 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps2200005 : stepsFrom 18 2200005 := steps_join certifiedSteps2000005 piece2200005

private theorem piece2420005 : stepsFrom 2200005 2420005 :=
  steps_of_nesting (s:=cell2200005) (t:=cell2420005) (by decide) locked2200005 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps2420005 : stepsFrom 18 2420005 := steps_join certifiedSteps2200005 piece2420005

private theorem piece2662005 : stepsFrom 2420005 2662005 :=
  steps_of_nesting (s:=cell2420005) (t:=cell2662005) (by decide) locked2420005 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps2662005 : stepsFrom 18 2662005 := steps_join certifiedSteps2420005 piece2662005

private theorem piece2928205 : stepsFrom 2662005 2928205 :=
  steps_of_nesting (s:=cell2662005) (t:=cell2928205) (by decide) locked2662005 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps2928205 : stepsFrom 18 2928205 := steps_join certifiedSteps2662005 piece2928205

private theorem piece3000000 : stepsFrom 2928205 3000000 :=
  steps_of_nesting (s:=cell2928205) (t:=cell3000000) (by decide) locked2928205 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps3000000 : stepsFrom 18 3000000 := steps_join certifiedSteps2928205 piece3000000

private theorem piece3300000 : stepsFrom 3000000 3300000 :=
  steps_of_nesting (s:=cell3000000) (t:=cell3300000) (by decide) locked3000000 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps3300000 : stepsFrom 18 3300000 := steps_join certifiedSteps3000000 piece3300000

private theorem piece3630000 : stepsFrom 3300000 3630000 :=
  steps_of_nesting (s:=cell3300000) (t:=cell3630000) (by decide) locked3300000 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps3630000 : stepsFrom 18 3630000 := steps_join certifiedSteps3300000 piece3630000

private theorem piece3993000 : stepsFrom 3630000 3993000 :=
  steps_of_nesting (s:=cell3630000) (t:=cell3993000) (by decide) locked3630000 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps3993000 : stepsFrom 18 3993000 := steps_join certifiedSteps3630000 piece3993000

#print axioms certifiedSteps3993000
end MinkowskiSeparation.CenterGrowth
