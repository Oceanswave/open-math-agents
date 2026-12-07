import PureData52
import PureBridge
import PureTails
namespace Pure52
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
def population : {n : ℕ // ones 177180822 (answerWord steps 52 177180822)=n} := ⟨100917816,by decide +kernel⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count68 : PrimeFourthCover.missed 68=251099285 := by
  have result := bounded_count (r:=68) (b:=352017101) (k:=52) (h:=0) (K:=75) base (by decide) steps
    177180822 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail52
  rw [show 352017101-base 52=177180822 by decide +kernel,population.property] at result
  exact result
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count213 : PrimeFourthCover.missed 213=251099287 := by
  have result := bounded_count (r:=213) (b:=352017101) (k:=52) (h:=2) (K:=75) base (by decide) steps
    177180822 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail52
  rw [show 352017101-base 52=177180822 by decide +kernel,population.property] at result
  exact result
end Pure52
