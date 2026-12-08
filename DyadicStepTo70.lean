import DyadicStepRanges
import LockSeedTo174
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem piece22 : stepsFrom 18 22 :=
  steps_of_nesting (s:=initialCell18) (t:=initialCell22) (by decide) locked18 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps22 : stepsFrom 18 22 := piece22

private theorem piece24 : stepsFrom 22 24 :=
  steps_of_nesting (s:=initialCell22) (t:=initialCell24) (by decide) locked22 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps24 : stepsFrom 18 24 := steps_join certifiedSteps22 piece24

private theorem piece28 : stepsFrom 24 28 :=
  steps_of_nesting (s:=initialCell24) (t:=initialCell28) (by decide) locked24 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps28 : stepsFrom 18 28 := steps_join certifiedSteps24 piece28

private theorem piece30 : stepsFrom 28 30 :=
  steps_of_nesting (s:=initialCell28) (t:=initialCell30) (by decide) locked28 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps30 : stepsFrom 18 30 := steps_join certifiedSteps28 piece30

private theorem piece35 : stepsFrom 30 35 :=
  steps_of_nesting (s:=initialCell30) (t:=initialCell35) (by decide) locked30 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps35 : stepsFrom 18 35 := steps_join certifiedSteps30 piece35

private theorem piece40 : stepsFrom 35 40 :=
  steps_of_nesting (s:=initialCell35) (t:=initialCell40) (by decide) locked35 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps40 : stepsFrom 18 40 := steps_join certifiedSteps35 piece40

private theorem piece41 : stepsFrom 40 41 :=
  steps_of_nesting (s:=initialCell40) (t:=initialCell41) (by decide) locked40 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps41 : stepsFrom 18 41 := steps_join certifiedSteps40 piece41

private theorem piece45 : stepsFrom 41 45 :=
  steps_of_nesting (s:=initialCell41) (t:=initialCell45) (by decide) locked41 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps45 : stepsFrom 18 45 := steps_join certifiedSteps41 piece45

private theorem piece49 : stepsFrom 45 49 :=
  steps_of_nesting (s:=initialCell45) (t:=initialCell49) (by decide) locked45 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps49 : stepsFrom 18 49 := steps_join certifiedSteps45 piece49

private theorem piece54 : stepsFrom 49 54 :=
  steps_of_nesting (s:=initialCell49) (t:=initialCell54) (by decide) locked49 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps54 : stepsFrom 18 54 := steps_join certifiedSteps49 piece54

private theorem piece62 : stepsFrom 54 62 :=
  steps_of_nesting (s:=initialCell54) (t:=initialCell62) (by decide) locked54 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps62 : stepsFrom 18 62 := steps_join certifiedSteps54 piece62

private theorem piece70 : stepsFrom 62 70 :=
  steps_of_nesting (s:=initialCell62) (t:=initialCell70) (by decide) locked62 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps70 : stepsFrom 18 70 := steps_join certifiedSteps62 piece70

#print axioms certifiedSteps70
end MinkowskiSeparation.CenterGrowth
