import PureData53
import PureBridge
import PureTails
namespace Pure53
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
def population : {n : ℕ // ones 196224994 (answerWord steps 53 196224994)=n} := ⟨114026114,by decide +kernel⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count69 : PrimeFourthCover.missed 69=276969953 := by
  have result := bounded_count (r:=69) (b:=390996067) (k:=53) (h:=0) (K:=75) base (by decide) steps
    196224994 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail53
  rw [show 390996067-base 53=196224994 by decide +kernel,population.property] at result
  exact result
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count214 : PrimeFourthCover.missed 214=276969955 := by
  have result := bounded_count (r:=214) (b:=390996067) (k:=53) (h:=2) (K:=75) base (by decide) steps
    196224994 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail53
  rw [show 390996067-base 53=196224994 by decide +kernel,population.property] at result
  exact result
end Pure53
