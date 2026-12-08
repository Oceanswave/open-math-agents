import DyadicStepTo448460
import LockJumpTo2000005
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem piece493306 : stepsFrom 448460 493306 :=
  steps_of_nesting (s:=cell448460) (t:=cell493306) (by decide) locked448460 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps493306 : stepsFrom 18 493306 := steps_join certifiedSteps448460 piece493306

private theorem piece542636 : stepsFrom 493306 542636 :=
  steps_of_nesting (s:=cell493306) (t:=cell542636) (by decide) locked493306 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps542636 : stepsFrom 18 542636 := steps_join certifiedSteps493306 piece542636

private theorem piece596899 : stepsFrom 542636 596899 :=
  steps_of_nesting (s:=cell542636) (t:=cell596899) (by decide) locked542636 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps596899 : stepsFrom 18 596899 := steps_join certifiedSteps542636 piece596899

private theorem piece656588 : stepsFrom 596899 656588 :=
  steps_of_nesting (s:=cell596899) (t:=cell656588) (by decide) locked596899 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps656588 : stepsFrom 18 656588 := steps_join certifiedSteps596899 piece656588

private theorem piece722246 : stepsFrom 656588 722246 :=
  steps_of_nesting (s:=cell656588) (t:=cell722246) (by decide) locked656588 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps722246 : stepsFrom 18 722246 := steps_join certifiedSteps656588 piece722246

private theorem piece794470 : stepsFrom 722246 794470 :=
  steps_of_nesting (s:=cell722246) (t:=cell794470) (by decide) locked722246 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps794470 : stepsFrom 18 794470 := steps_join certifiedSteps722246 piece794470

private theorem piece873917 : stepsFrom 794470 873917 :=
  steps_of_nesting (s:=cell794470) (t:=cell873917) (by decide) locked794470 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps873917 : stepsFrom 18 873917 := steps_join certifiedSteps794470 piece873917

private theorem piece961308 : stepsFrom 873917 961308 :=
  steps_of_nesting (s:=cell873917) (t:=cell961308) (by decide) locked873917 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps961308 : stepsFrom 18 961308 := steps_join certifiedSteps873917 piece961308

private theorem piece1057438 : stepsFrom 961308 1057438 :=
  steps_of_nesting (s:=cell961308) (t:=cell1057438) (by decide) locked961308 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps1057438 : stepsFrom 18 1057438 := steps_join certifiedSteps961308 piece1057438

private theorem piece1163181 : stepsFrom 1057438 1163181 :=
  steps_of_nesting (s:=cell1057438) (t:=cell1163181) (by decide) locked1057438 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps1163181 : stepsFrom 18 1163181 := steps_join certifiedSteps1057438 piece1163181

private theorem piece1279499 : stepsFrom 1163181 1279499 :=
  steps_of_nesting (s:=cell1163181) (t:=cell1279499) (by decide) locked1163181 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps1279499 : stepsFrom 18 1279499 := steps_join certifiedSteps1163181 piece1279499

private theorem piece1407448 : stepsFrom 1279499 1407448 :=
  steps_of_nesting (s:=cell1279499) (t:=cell1407448) (by decide) locked1279499 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps1407448 : stepsFrom 18 1407448 := steps_join certifiedSteps1279499 piece1407448

#print axioms certifiedSteps1407448
end MinkowskiSeparation.CenterGrowth
