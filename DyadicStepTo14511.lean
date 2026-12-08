import DyadicStepTo4937
import LockJumpTo21244
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem piece5442 : stepsFrom 4937 5442 :=
  steps_of_nesting (s:=initialCell4937) (t:=initialCell5442) (by decide) locked4937 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps5442 : stepsFrom 18 5442 := steps_join certifiedSteps4937 piece5442

private theorem piece5998 : stepsFrom 5442 5998 :=
  steps_of_nesting (s:=initialCell5442) (t:=initialCell5998) (by decide) locked5442 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps5998 : stepsFrom 18 5998 := steps_join certifiedSteps5442 piece5998

private theorem piece6609 : stepsFrom 5998 6609 :=
  steps_of_nesting (s:=initialCell5998) (t:=initialCell6609) (by decide) locked5998 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps6609 : stepsFrom 18 6609 := steps_join certifiedSteps5998 piece6609

private theorem piece7281 : stepsFrom 6609 7281 :=
  steps_of_nesting (s:=initialCell6609) (t:=initialCell7281) (by decide) locked6609 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps7281 : stepsFrom 18 7281 := steps_join certifiedSteps6609 piece7281

private theorem piece8021 : stepsFrom 7281 8021 :=
  steps_of_nesting (s:=initialCell7281) (t:=initialCell8021) (by decide) locked7281 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps8021 : stepsFrom 18 8021 := steps_join certifiedSteps7281 piece8021

private theorem piece8192 : stepsFrom 8021 8192 :=
  steps_of_nesting (s:=initialCell8021) (t:=Strong.terminal) (by decide) locked8021 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps8192 : stepsFrom 18 8192 := steps_join certifiedSteps8021 piece8192

private theorem piece9011 : stepsFrom 8192 9011 :=
  steps_of_nesting (s:=Strong.terminal) (t:=cell9011) (by decide) locked8192 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps9011 : stepsFrom 18 9011 := steps_join certifiedSteps8192 piece9011

private theorem piece9912 : stepsFrom 9011 9912 :=
  steps_of_nesting (s:=cell9011) (t:=cell9912) (by decide) locked9011 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps9912 : stepsFrom 18 9912 := steps_join certifiedSteps9011 piece9912

private theorem piece10903 : stepsFrom 9912 10903 :=
  steps_of_nesting (s:=cell9912) (t:=cell10903) (by decide) locked9912 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps10903 : stepsFrom 18 10903 := steps_join certifiedSteps9912 piece10903

private theorem piece11993 : stepsFrom 10903 11993 :=
  steps_of_nesting (s:=cell10903) (t:=cell11993) (by decide) locked10903 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps11993 : stepsFrom 18 11993 := steps_join certifiedSteps10903 piece11993

private theorem piece13192 : stepsFrom 11993 13192 :=
  steps_of_nesting (s:=cell11993) (t:=cell13192) (by decide) locked11993 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps13192 : stepsFrom 18 13192 := steps_join certifiedSteps11993 piece13192

private theorem piece14511 : stepsFrom 13192 14511 :=
  steps_of_nesting (s:=cell13192) (t:=cell14511) (by decide) locked13192 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps14511 : stepsFrom 18 14511 := steps_join certifiedSteps13192 piece14511

#print axioms certifiedSteps14511
end MinkowskiSeparation.CenterGrowth
