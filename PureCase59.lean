import PureData59
import PureBridge
import PureTails
namespace Pure59
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
def population : {n : ℕ // ones 288735560 (answerWord steps 59 288735560)=n} := ⟨147922162,by decide +kernel⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count75 : PrimeFourthCover.missed 75=487818523 := by
  have result := bounded_count (r:=75) (b:=635740685) (k:=59) (h:=0) (K:=75) base (by decide) steps
    288735560 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail59
  rw [show 635740685-base 59=288735560 by decide +kernel,population.property] at result
  exact result
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count220 : PrimeFourthCover.missed 220=487818525 := by
  have result := bounded_count (r:=220) (b:=635740685) (k:=59) (h:=2) (K:=75) base (by decide) steps
    288735560 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail59
  rw [show 635740685-base 59=288735560 by decide +kernel,population.property] at result
  exact result
end Pure59
