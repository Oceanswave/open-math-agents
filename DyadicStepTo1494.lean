import DyadicStepTo398
import LockSeedTo1494
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem piece449 : stepsFrom 398 449 :=
  steps_of_nesting (s:=initialCell398) (t:=initialCell449) (by decide) locked398 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps449 : stepsFrom 18 449 := steps_join certifiedSteps398 piece449

private theorem piece505 : stepsFrom 449 505 :=
  steps_of_nesting (s:=initialCell449) (t:=initialCell505) (by decide) locked449 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps505 : stepsFrom 18 505 := steps_join certifiedSteps449 piece505

private theorem piece567 : stepsFrom 505 567 :=
  steps_of_nesting (s:=initialCell505) (t:=initialCell567) (by decide) locked505 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps567 : stepsFrom 18 567 := steps_join certifiedSteps505 piece567

private theorem piece635 : stepsFrom 567 635 :=
  steps_of_nesting (s:=initialCell567) (t:=initialCell635) (by decide) locked567 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps635 : stepsFrom 18 635 := steps_join certifiedSteps567 piece635

private theorem piece710 : stepsFrom 635 710 :=
  steps_of_nesting (s:=initialCell635) (t:=initialCell710) (by decide) locked635 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps710 : stepsFrom 18 710 := steps_join certifiedSteps635 piece710

private theorem piece793 : stepsFrom 710 793 :=
  steps_of_nesting (s:=initialCell710) (t:=initialCell793) (by decide) locked710 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps793 : stepsFrom 18 793 := steps_join certifiedSteps710 piece793

private theorem piece884 : stepsFrom 793 884 :=
  steps_of_nesting (s:=initialCell793) (t:=initialCell884) (by decide) locked793 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps884 : stepsFrom 18 884 := steps_join certifiedSteps793 piece884

private theorem piece984 : stepsFrom 884 984 :=
  steps_of_nesting (s:=initialCell884) (t:=initialCell984) (by decide) locked884 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps984 : stepsFrom 18 984 := steps_join certifiedSteps884 piece984

private theorem piece1094 : stepsFrom 984 1094 :=
  steps_of_nesting (s:=initialCell984) (t:=initialCell1094) (by decide) locked984 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps1094 : stepsFrom 18 1094 := steps_join certifiedSteps984 piece1094

private theorem piece1215 : stepsFrom 1094 1215 :=
  steps_of_nesting (s:=initialCell1094) (t:=initialCell1215) (by decide) locked1094 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps1215 : stepsFrom 18 1215 := steps_join certifiedSteps1094 piece1215

private theorem piece1348 : stepsFrom 1215 1348 :=
  steps_of_nesting (s:=initialCell1215) (t:=initialCell1348) (by decide) locked1215 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps1348 : stepsFrom 18 1348 := steps_join certifiedSteps1215 piece1348

private theorem piece1494 : stepsFrom 1348 1494 :=
  steps_of_nesting (s:=initialCell1348) (t:=initialCell1494) (by decide) locked1348 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps1494 : stepsFrom 18 1494 := steps_join certifiedSteps1348 piece1494

#print axioms certifiedSteps1494
end MinkowskiSeparation.CenterGrowth
