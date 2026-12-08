import DyadicStepTo1494
import LockSeedTo8192
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem piece1655 : stepsFrom 1494 1655 :=
  steps_of_nesting (s:=initialCell1494) (t:=initialCell1655) (by decide) locked1494 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps1655 : stepsFrom 18 1655 := steps_join certifiedSteps1494 piece1655

private theorem piece1832 : stepsFrom 1655 1832 :=
  steps_of_nesting (s:=initialCell1655) (t:=initialCell1832) (by decide) locked1655 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps1832 : stepsFrom 18 1832 := steps_join certifiedSteps1655 piece1832

private theorem piece2027 : stepsFrom 1832 2027 :=
  steps_of_nesting (s:=initialCell1832) (t:=initialCell2027) (by decide) locked1832 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps2027 : stepsFrom 18 2027 := steps_join certifiedSteps1832 piece2027

private theorem piece2241 : stepsFrom 2027 2241 :=
  steps_of_nesting (s:=initialCell2027) (t:=initialCell2241) (by decide) locked2027 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps2241 : stepsFrom 18 2241 := steps_join certifiedSteps2027 piece2241

private theorem piece2477 : stepsFrom 2241 2477 :=
  steps_of_nesting (s:=initialCell2241) (t:=initialCell2477) (by decide) locked2241 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps2477 : stepsFrom 18 2477 := steps_join certifiedSteps2241 piece2477

private theorem piece2736 : stepsFrom 2477 2736 :=
  steps_of_nesting (s:=initialCell2477) (t:=initialCell2736) (by decide) locked2477 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps2736 : stepsFrom 18 2736 := steps_join certifiedSteps2477 piece2736

private theorem piece3021 : stepsFrom 2736 3021 :=
  steps_of_nesting (s:=initialCell2736) (t:=initialCell3021) (by decide) locked2736 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps3021 : stepsFrom 18 3021 := steps_join certifiedSteps2736 piece3021

private theorem piece3335 : stepsFrom 3021 3335 :=
  steps_of_nesting (s:=initialCell3021) (t:=initialCell3335) (by decide) locked3021 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps3335 : stepsFrom 18 3335 := steps_join certifiedSteps3021 piece3335

private theorem piece3680 : stepsFrom 3335 3680 :=
  steps_of_nesting (s:=initialCell3335) (t:=initialCell3680) (by decide) locked3335 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps3680 : stepsFrom 18 3680 := steps_join certifiedSteps3335 piece3680

private theorem piece4060 : stepsFrom 3680 4060 :=
  steps_of_nesting (s:=initialCell3680) (t:=initialCell4060) (by decide) locked3680 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps4060 : stepsFrom 18 4060 := steps_join certifiedSteps3680 piece4060

private theorem piece4478 : stepsFrom 4060 4478 :=
  steps_of_nesting (s:=initialCell4060) (t:=initialCell4478) (by decide) locked4060 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps4478 : stepsFrom 18 4478 := steps_join certifiedSteps4060 piece4478

private theorem piece4937 : stepsFrom 4478 4937 :=
  steps_of_nesting (s:=initialCell4478) (t:=initialCell4937) (by decide) locked4478 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps4937 : stepsFrom 18 4937 := steps_join certifiedSteps4478 piece4937

#print axioms certifiedSteps4937
end MinkowskiSeparation.CenterGrowth
