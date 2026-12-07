import PureData55
import PureBridge
import PureTails
namespace Pure55
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
def population : {n : ℕ // ones 234001116 (answerWord steps 55 234001116)=n} := ⟨137099427,by decide +kernel⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count71 : PrimeFourthCover.missed 71=335963157 := by
  have result := bounded_count (r:=71) (b:=473062584) (k:=55) (h:=0) (K:=75) base (by decide) steps
    234001116 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail55
  rw [show 473062584-base 55=234001116 by decide +kernel,population.property] at result
  exact result
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count216 : PrimeFourthCover.missed 216=335963159 := by
  have result := bounded_count (r:=216) (b:=473062584) (k:=55) (h:=2) (K:=75) base (by decide) steps
    234001116 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail55
  rw [show 473062584-base 55=234001116 by decide +kernel,population.property] at result
  exact result
end Pure55
