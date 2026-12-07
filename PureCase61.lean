import PureData61
import PureBridge
import PureTails
namespace Pure61
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
def population : {n : ℕ // ones 357542281 (answerWord steps 61 357542281)=n} := ⟨197175775,by decide +kernel⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count77 : PrimeFourthCover.missed 77=583362572 := by
  have result := bounded_count (r:=77) (b:=780538347) (k:=61) (h:=0) (K:=75) base (by decide) steps
    357542281 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail61
  rw [show 780538347-base 61=357542281 by decide +kernel,population.property] at result
  exact result
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count222 : PrimeFourthCover.missed 222=583362574 := by
  have result := bounded_count (r:=222) (b:=780538347) (k:=61) (h:=2) (K:=75) base (by decide) steps
    357542281 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail61
  rw [show 780538347-base 61=357542281 by decide +kernel,population.property] at result
  exact result
end Pure61
