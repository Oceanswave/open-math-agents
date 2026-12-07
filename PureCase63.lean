import PureData63
import PureBridge
import PureTails
namespace Pure63
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
def population : {n : ℕ // ones 442099162 (answerWord steps 63 442099162)=n} := ⟨253352107,by decide +kernel⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count79 : PrimeFourthCover.missed 79=693809638 := by
  have result := bounded_count (r:=79) (b:=947161745) (k:=63) (h:=0) (K:=75) base (by decide) steps
    442099162 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail63
  rw [show 947161745-base 63=442099162 by decide +kernel,population.property] at result
  exact result
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count224 : PrimeFourthCover.missed 224=693809640 := by
  have result := bounded_count (r:=224) (b:=947161745) (k:=63) (h:=2) (K:=75) base (by decide) steps
    442099162 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail63
  rw [show 947161745-base 63=442099162 by decide +kernel,population.property] at result
  exact result
end Pure63
