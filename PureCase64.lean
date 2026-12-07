import PureData64
import PureBridge
import PureTails
namespace Pure64
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
def population : {n : ℕ // ones 481741037 (answerWord steps 64 481741037)=n} := ⟨281710877,by decide +kernel⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count80 : PrimeFourthCover.missed 80=755107796 := by
  have result := bounded_count (r:=80) (b:=1036818673) (k:=64) (h:=0) (K:=75) base (by decide) steps
    481741037 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail64
  rw [show 1036818673-base 64=481741037 by decide +kernel,population.property] at result
  exact result
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count225 : PrimeFourthCover.missed 225=755107798 := by
  have result := bounded_count (r:=225) (b:=1036818673) (k:=64) (h:=2) (K:=75) base (by decide) steps
    481741037 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail64
  rw [show 1036818673-base 64=481741037 by decide +kernel,population.property] at result
  exact result
end Pure64
