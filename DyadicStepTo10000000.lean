import DyadicStepTo3993000
import LockJumpTo10000000
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem piece4392300 : stepsFrom 3993000 4392300 :=
  steps_of_nesting (s:=cell3993000) (t:=cell4392300) (by decide) locked3993000 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps4392300 : stepsFrom 18 4392300 := steps_join certifiedSteps3993000 piece4392300

private theorem piece4831530 : stepsFrom 4392300 4831530 :=
  steps_of_nesting (s:=cell4392300) (t:=cell4831530) (by decide) locked4392300 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps4831530 : stepsFrom 18 4831530 := steps_join certifiedSteps4392300 piece4831530

private theorem piece5000000 : stepsFrom 4831530 5000000 :=
  steps_of_nesting (s:=cell4831530) (t:=cell5000000) (by decide) locked4831530 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps5000000 : stepsFrom 18 5000000 := steps_join certifiedSteps4831530 piece5000000

private theorem piece5500000 : stepsFrom 5000000 5500000 :=
  steps_of_nesting (s:=cell5000000) (t:=cell5500000) (by decide) locked5000000 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps5500000 : stepsFrom 18 5500000 := steps_join certifiedSteps5000000 piece5500000

private theorem piece6050000 : stepsFrom 5500000 6050000 :=
  steps_of_nesting (s:=cell5500000) (t:=cell6050000) (by decide) locked5500000 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps6050000 : stepsFrom 18 6050000 := steps_join certifiedSteps5500000 piece6050000

private theorem piece6655000 : stepsFrom 6050000 6655000 :=
  steps_of_nesting (s:=cell6050000) (t:=cell6655000) (by decide) locked6050000 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps6655000 : stepsFrom 18 6655000 := steps_join certifiedSteps6050000 piece6655000

private theorem piece7320500 : stepsFrom 6655000 7320500 :=
  steps_of_nesting (s:=cell6655000) (t:=cell7320500) (by decide) locked6655000 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps7320500 : stepsFrom 18 7320500 := steps_join certifiedSteps6655000 piece7320500

private theorem piece8052550 : stepsFrom 7320500 8052550 :=
  steps_of_nesting (s:=cell7320500) (t:=cell8052550) (by decide) locked7320500 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps8052550 : stepsFrom 18 8052550 := steps_join certifiedSteps7320500 piece8052550

private theorem piece8857805 : stepsFrom 8052550 8857805 :=
  steps_of_nesting (s:=cell8052550) (t:=cell8857805) (by decide) locked8052550 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps8857805 : stepsFrom 18 8857805 := steps_join certifiedSteps8052550 piece8857805

private theorem piece9743585 : stepsFrom 8857805 9743585 :=
  steps_of_nesting (s:=cell8857805) (t:=cell9743585) (by decide) locked8857805 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps9743585 : stepsFrom 18 9743585 := steps_join certifiedSteps8857805 piece9743585

private theorem piece10000000 : stepsFrom 9743585 10000000 :=
  steps_of_nesting (s:=cell9743585) (t:=cell10000000) (by decide) locked9743585 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps10000000 : stepsFrom 18 10000000 := steps_join certifiedSteps9743585 piece10000000

#print axioms certifiedSteps10000000
end MinkowskiSeparation.CenterGrowth
