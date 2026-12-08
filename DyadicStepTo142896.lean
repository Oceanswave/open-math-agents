import DyadicStepTo45534
import LockJumpTo142896
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem piece50087 : stepsFrom 45534 50087 :=
  steps_of_nesting (s:=cell45534) (t:=cell50087) (by decide) locked45534 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps50087 : stepsFrom 18 50087 := steps_join certifiedSteps45534 piece50087

private theorem piece55095 : stepsFrom 50087 55095 :=
  steps_of_nesting (s:=cell50087) (t:=cell55095) (by decide) locked50087 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps55095 : stepsFrom 18 55095 := steps_join certifiedSteps50087 piece55095

private theorem piece60604 : stepsFrom 55095 60604 :=
  steps_of_nesting (s:=cell55095) (t:=cell60604) (by decide) locked55095 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps60604 : stepsFrom 18 60604 := steps_join certifiedSteps55095 piece60604

private theorem piece66664 : stepsFrom 60604 66664 :=
  steps_of_nesting (s:=cell60604) (t:=cell66664) (by decide) locked60604 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps66664 : stepsFrom 18 66664 := steps_join certifiedSteps60604 piece66664

private theorem piece73330 : stepsFrom 66664 73330 :=
  steps_of_nesting (s:=cell66664) (t:=cell73330) (by decide) locked66664 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps73330 : stepsFrom 18 73330 := steps_join certifiedSteps66664 piece73330

private theorem piece80663 : stepsFrom 73330 80663 :=
  steps_of_nesting (s:=cell73330) (t:=cell80663) (by decide) locked73330 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps80663 : stepsFrom 18 80663 := steps_join certifiedSteps73330 piece80663

private theorem piece88729 : stepsFrom 80663 88729 :=
  steps_of_nesting (s:=cell80663) (t:=cell88729) (by decide) locked80663 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps88729 : stepsFrom 18 88729 := steps_join certifiedSteps80663 piece88729

private theorem piece97601 : stepsFrom 88729 97601 :=
  steps_of_nesting (s:=cell88729) (t:=cell97601) (by decide) locked88729 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps97601 : stepsFrom 18 97601 := steps_join certifiedSteps88729 piece97601

private theorem piece107361 : stepsFrom 97601 107361 :=
  steps_of_nesting (s:=cell97601) (t:=cell107361) (by decide) locked97601 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps107361 : stepsFrom 18 107361 := steps_join certifiedSteps97601 piece107361

private theorem piece118097 : stepsFrom 107361 118097 :=
  steps_of_nesting (s:=cell107361) (t:=cell118097) (by decide) locked107361 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps118097 : stepsFrom 18 118097 := steps_join certifiedSteps107361 piece118097

private theorem piece129906 : stepsFrom 118097 129906 :=
  steps_of_nesting (s:=cell118097) (t:=cell129906) (by decide) locked118097 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps129906 : stepsFrom 18 129906 := steps_join certifiedSteps118097 piece129906

private theorem piece142896 : stepsFrom 129906 142896 :=
  steps_of_nesting (s:=cell129906) (t:=cell142896) (by decide) locked129906 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps142896 : stepsFrom 18 142896 := steps_join certifiedSteps129906 piece142896

#print axioms certifiedSteps142896
end MinkowskiSeparation.CenterGrowth
