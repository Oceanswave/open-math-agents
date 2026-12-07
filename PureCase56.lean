import PureData56
import PureBridge
import PureTails
namespace Pure56
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
def population : {n : ℕ // ones 185226912 (answerWord steps 56 185226912)=n} := ⟨79391736,by decide +kernel⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count72 : PrimeFourthCover.missed 72=369427225 := by
  have result := bounded_count (r:=72) (b:=448818961) (k:=56) (h:=0) (K:=75) base (by decide) steps
    185226912 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail56
  rw [show 448818961-base 56=185226912 by decide +kernel,population.property] at result
  exact result
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count217 : PrimeFourthCover.missed 217=369427227 := by
  have result := bounded_count (r:=217) (b:=448818961) (k:=56) (h:=2) (K:=75) base (by decide) steps
    185226912 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail56
  rw [show 448818961-base 56=185226912 by decide +kernel,population.property] at result
  exact result
end Pure56
