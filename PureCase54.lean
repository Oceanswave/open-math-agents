import PureData54
import PureBridge
import PureTails
namespace Pure54
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
def population : {n : ℕ // ones 214399205 (answerWord steps 54 214399205)=n} := ⟨125784090,by decide +kernel⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count70 : PrimeFourthCover.missed 70=305203331 := by
  have result := bounded_count (r:=70) (b:=430987421) (k:=54) (h:=0) (K:=75) base (by decide) steps
    214399205 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail54
  rw [show 430987421-base 54=214399205 by decide +kernel,population.property] at result
  exact result
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count215 : PrimeFourthCover.missed 215=305203333 := by
  have result := bounded_count (r:=215) (b:=430987421) (k:=54) (h:=2) (K:=75) base (by decide) steps
    214399205 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail54
  rw [show 430987421-base 54=214399205 by decide +kernel,population.property] at result
  exact result
end Pure54
