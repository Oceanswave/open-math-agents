import PureData60
import PureBridge
import PureTails
namespace Pure60
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
def population : {n : ℕ // ones 320933219 (answerWord steps 60 320933219)=n} := ⟨171135159,by decide +kernel⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count76 : PrimeFourthCover.missed 76=533815160 := by
  have result := bounded_count (r:=76) (b:=704950319) (k:=60) (h:=0) (K:=75) base (by decide) steps
    320933219 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail60
  rw [show 704950319-base 60=320933219 by decide +kernel,population.property] at result
  exact result
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count221 : PrimeFourthCover.missed 221=533815162 := by
  have result := bounded_count (r:=221) (b:=704950319) (k:=60) (h:=2) (K:=75) base (by decide) steps
    320933219 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail60
  rw [show 704950319-base 60=320933219 by decide +kernel,population.property] at result
  exact result
end Pure60
