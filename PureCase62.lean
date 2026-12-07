import PureData62
import PureBridge
import PureTails
namespace Pure62
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
def population : {n : ℕ // ones 398204588 (answerWord steps 62 398204588)=n} := ⟨224555650,by decide +kernel⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count78 : PrimeFourthCover.missed 78=636636358 := by
  have result := bounded_count (r:=78) (b:=861192008) (k:=62) (h:=0) (K:=75) base (by decide) steps
    398204588 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail62
  rw [show 861192008-base 62=398204588 by decide +kernel,population.property] at result
  exact result
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count223 : PrimeFourthCover.missed 223=636636360 := by
  have result := bounded_count (r:=223) (b:=861192008) (k:=62) (h:=2) (K:=75) base (by decide) steps
    398204588 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail62
  rw [show 861192008-base 62=398204588 by decide +kernel,population.property] at result
  exact result
end Pure62
