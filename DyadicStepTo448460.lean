import DyadicStepTo142896
import LockJumpTo961308
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem piece157185 : stepsFrom 142896 157185 :=
  steps_of_nesting (s:=cell142896) (t:=cell157185) (by decide) locked142896 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps157185 : stepsFrom 18 157185 := steps_join certifiedSteps142896 piece157185

private theorem piece172903 : stepsFrom 157185 172903 :=
  steps_of_nesting (s:=cell157185) (t:=cell172903) (by decide) locked157185 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps172903 : stepsFrom 18 172903 := steps_join certifiedSteps157185 piece172903

private theorem piece190193 : stepsFrom 172903 190193 :=
  steps_of_nesting (s:=cell172903) (t:=cell190193) (by decide) locked172903 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps190193 : stepsFrom 18 190193 := steps_join certifiedSteps172903 piece190193

private theorem piece209212 : stepsFrom 190193 209212 :=
  steps_of_nesting (s:=cell190193) (t:=cell209212) (by decide) locked190193 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps209212 : stepsFrom 18 209212 := steps_join certifiedSteps190193 piece209212

private theorem piece230133 : stepsFrom 209212 230133 :=
  steps_of_nesting (s:=cell209212) (t:=cell230133) (by decide) locked209212 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps230133 : stepsFrom 18 230133 := steps_join certifiedSteps209212 piece230133

private theorem piece253146 : stepsFrom 230133 253146 :=
  steps_of_nesting (s:=cell230133) (t:=cell253146) (by decide) locked230133 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps253146 : stepsFrom 18 253146 := steps_join certifiedSteps230133 piece253146

private theorem piece278460 : stepsFrom 253146 278460 :=
  steps_of_nesting (s:=cell253146) (t:=cell278460) (by decide) locked253146 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps278460 : stepsFrom 18 278460 := steps_join certifiedSteps253146 piece278460

private theorem piece306306 : stepsFrom 278460 306306 :=
  steps_of_nesting (s:=cell278460) (t:=cell306306) (by decide) locked278460 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps306306 : stepsFrom 18 306306 := steps_join certifiedSteps278460 piece306306

private theorem piece336936 : stepsFrom 306306 336936 :=
  steps_of_nesting (s:=cell306306) (t:=cell336936) (by decide) locked306306 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps336936 : stepsFrom 18 336936 := steps_join certifiedSteps306306 piece336936

private theorem piece370629 : stepsFrom 336936 370629 :=
  steps_of_nesting (s:=cell336936) (t:=cell370629) (by decide) locked336936 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps370629 : stepsFrom 18 370629 := steps_join certifiedSteps336936 piece370629

private theorem piece407691 : stepsFrom 370629 407691 :=
  steps_of_nesting (s:=cell370629) (t:=cell407691) (by decide) locked370629 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps407691 : stepsFrom 18 407691 := steps_join certifiedSteps370629 piece407691

private theorem piece448460 : stepsFrom 407691 448460 :=
  steps_of_nesting (s:=cell407691) (t:=cell448460) (by decide) locked407691 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps448460 : stepsFrom 18 448460 := steps_join certifiedSteps407691 piece448460

#print axioms certifiedSteps448460
end MinkowskiSeparation.CenterGrowth
