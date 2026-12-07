import PureData58
import PureBridge
import PureTails
namespace Pure58
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
def population : {n : ℕ // ones 254746593 (answerWord steps 58 254746593)=n} := ⟨125853844,by decide +kernel⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count74 : PrimeFourthCover.missed 74=445189329 := by
  have result := bounded_count (r:=74) (b:=571043173) (k:=58) (h:=0) (K:=75) base (by decide) steps
    254746593 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail58
  rw [show 571043173-base 58=254746593 by decide +kernel,population.property] at result
  exact result
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count219 : PrimeFourthCover.missed 219=445189331 := by
  have result := bounded_count (r:=219) (b:=571043173) (k:=58) (h:=2) (K:=75) base (by decide) steps
    254746593 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail58
  rw [show 571043173-base 58=254746593 by decide +kernel,population.property] at result
  exact result
end Pure58
