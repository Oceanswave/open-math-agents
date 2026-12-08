import DyadicStepTo70
import LockSeedTo567
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem piece80 : stepsFrom 70 80 :=
  steps_of_nesting (s:=initialCell70) (t:=initialCell80) (by decide) locked70 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps80 : stepsFrom 18 80 := steps_join certifiedSteps70 piece80

private theorem piece92 : stepsFrom 80 92 :=
  steps_of_nesting (s:=initialCell80) (t:=initialCell92) (by decide) locked80 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps92 : stepsFrom 18 92 := steps_join certifiedSteps80 piece92

private theorem piece107 : stepsFrom 92 107 :=
  steps_of_nesting (s:=initialCell92) (t:=initialCell107) (by decide) locked92 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps107 : stepsFrom 18 107 := steps_join certifiedSteps92 piece107

private theorem piece126 : stepsFrom 107 126 :=
  steps_of_nesting (s:=initialCell107) (t:=initialCell126) (by decide) locked107 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps126 : stepsFrom 18 126 := steps_join certifiedSteps107 piece126

private theorem piece148 : stepsFrom 126 148 :=
  steps_of_nesting (s:=initialCell126) (t:=initialCell148) (by decide) locked126 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps148 : stepsFrom 18 148 := steps_join certifiedSteps126 piece148

private theorem piece174 : stepsFrom 148 174 :=
  steps_of_nesting (s:=initialCell148) (t:=initialCell174) (by decide) locked148 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps174 : stepsFrom 18 174 := steps_join certifiedSteps148 piece174

private theorem piece203 : stepsFrom 174 203 :=
  steps_of_nesting (s:=initialCell174) (t:=initialCell203) (by decide) locked174 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps203 : stepsFrom 18 203 := steps_join certifiedSteps174 piece203

private theorem piece235 : stepsFrom 203 235 :=
  steps_of_nesting (s:=initialCell203) (t:=initialCell235) (by decide) locked203 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps235 : stepsFrom 18 235 := steps_join certifiedSteps203 piece235

private theorem piece270 : stepsFrom 235 270 :=
  steps_of_nesting (s:=initialCell235) (t:=initialCell270) (by decide) locked235 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps270 : stepsFrom 18 270 := steps_join certifiedSteps235 piece270

private theorem piece309 : stepsFrom 270 309 :=
  steps_of_nesting (s:=initialCell270) (t:=initialCell309) (by decide) locked270 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps309 : stepsFrom 18 309 := steps_join certifiedSteps270 piece309

private theorem piece351 : stepsFrom 309 351 :=
  steps_of_nesting (s:=initialCell309) (t:=initialCell351) (by decide) locked309 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps351 : stepsFrom 18 351 := steps_join certifiedSteps309 piece351

private theorem piece398 : stepsFrom 351 398 :=
  steps_of_nesting (s:=initialCell351) (t:=initialCell398) (by decide) locked351 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps398 : stepsFrom 18 398 := steps_join certifiedSteps351 piece398

#print axioms certifiedSteps398
end MinkowskiSeparation.CenterGrowth
