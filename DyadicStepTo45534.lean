import DyadicStepTo14511
import LockJumpTo55095
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem piece15962 : stepsFrom 14511 15962 :=
  steps_of_nesting (s:=cell14511) (t:=cell15962) (by decide) locked14511 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps15962 : stepsFrom 18 15962 := steps_join certifiedSteps14511 piece15962

private theorem piece17558 : stepsFrom 15962 17558 :=
  steps_of_nesting (s:=cell15962) (t:=cell17558) (by decide) locked15962 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps17558 : stepsFrom 18 17558 := steps_join certifiedSteps15962 piece17558

private theorem piece19313 : stepsFrom 17558 19313 :=
  steps_of_nesting (s:=cell17558) (t:=cell19313) (by decide) locked17558 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps19313 : stepsFrom 18 19313 := steps_join certifiedSteps17558 piece19313

private theorem piece21244 : stepsFrom 19313 21244 :=
  steps_of_nesting (s:=cell19313) (t:=cell21244) (by decide) locked19313 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps21244 : stepsFrom 18 21244 := steps_join certifiedSteps19313 piece21244

private theorem piece23368 : stepsFrom 21244 23368 :=
  steps_of_nesting (s:=cell21244) (t:=cell23368) (by decide) locked21244 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps23368 : stepsFrom 18 23368 := steps_join certifiedSteps21244 piece23368

private theorem piece25704 : stepsFrom 23368 25704 :=
  steps_of_nesting (s:=cell23368) (t:=cell25704) (by decide) locked23368 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps25704 : stepsFrom 18 25704 := steps_join certifiedSteps23368 piece25704

private theorem piece28274 : stepsFrom 25704 28274 :=
  steps_of_nesting (s:=cell25704) (t:=cell28274) (by decide) locked25704 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps28274 : stepsFrom 18 28274 := steps_join certifiedSteps25704 piece28274

private theorem piece31101 : stepsFrom 28274 31101 :=
  steps_of_nesting (s:=cell28274) (t:=cell31101) (by decide) locked28274 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps31101 : stepsFrom 18 31101 := steps_join certifiedSteps28274 piece31101

private theorem piece34211 : stepsFrom 31101 34211 :=
  steps_of_nesting (s:=cell31101) (t:=cell34211) (by decide) locked31101 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps34211 : stepsFrom 18 34211 := steps_join certifiedSteps31101 piece34211

private theorem piece37632 : stepsFrom 34211 37632 :=
  steps_of_nesting (s:=cell34211) (t:=cell37632) (by decide) locked34211 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps37632 : stepsFrom 18 37632 := steps_join certifiedSteps34211 piece37632

private theorem piece41395 : stepsFrom 37632 41395 :=
  steps_of_nesting (s:=cell37632) (t:=cell41395) (by decide) locked37632 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps41395 : stepsFrom 18 41395 := steps_join certifiedSteps37632 piece41395

private theorem piece45534 : stepsFrom 41395 45534 :=
  steps_of_nesting (s:=cell41395) (t:=cell45534) (by decide) locked41395 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps45534 : stepsFrom 18 45534 := steps_join certifiedSteps41395 piece45534

#print axioms certifiedSteps45534
end MinkowskiSeparation.CenterGrowth
