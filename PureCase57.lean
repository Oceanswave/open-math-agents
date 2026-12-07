import PureData57
import PureBridge
import PureTails
namespace Pure57
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
def population : {n : ℕ // ones 219658111 (answerWord steps 57 219658111)=n} := ⟨103454123,by decide +kernel⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count73 : PrimeFourthCover.missed 73=405774535 := by
  have result := bounded_count (r:=73) (b:=509228658) (k:=57) (h:=0) (K:=75) base (by decide) steps
    219658111 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail57
  rw [show 509228658-base 57=219658111 by decide +kernel,population.property] at result
  exact result
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count218 : PrimeFourthCover.missed 218=405774537 := by
  have result := bounded_count (r:=218) (b:=509228658) (k:=57) (h:=2) (K:=75) base (by decide) steps
    219658111 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail57
  rw [show 509228658-base 57=219658111 by decide +kernel,population.property] at result
  exact result
end Pure57
