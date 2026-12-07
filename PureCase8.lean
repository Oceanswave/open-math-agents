import PureData8
import PureBridge
import EightTail
namespace Pure8
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
def population : {n : ℕ // ones 15967518 (answerWord steps 8 15967518)=n} := ⟨15227454,by decide +kernel⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count89 : PrimeFourthCover.missed 89=749106 := by
  have result := bounded_count (r:=89) (b:=15976560) (k:=8) (h:=0) (K:=75) base (by decide) steps
    15967518 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (fun _ a c => PrimeFourthCover.Eight.all_eight a c)
  rw [show 15976560-base 8=15967518 by decide +kernel,population.property] at result
  exact result
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count153 : PrimeFourthCover.missed 153=749108 := by
  have result := bounded_count (r:=153) (b:=15976560) (k:=8) (h:=2) (K:=75) base (by decide) steps
    15967518 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (fun _ a c => PrimeFourthCover.Eight.all_eight a c)
  rw [show 15976560-base 8=15967518 by decide +kernel,population.property] at result
  exact result
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count234 : PrimeFourthCover.missed 234=749108 := by
  have result := bounded_count (r:=234) (b:=15976560) (k:=8) (h:=2) (K:=75) base (by decide) steps
    15967518 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (fun _ a c => PrimeFourthCover.Eight.all_eight a c)
  rw [show 15976560-base 8=15967518 by decide +kernel,population.property] at result
  exact result
end Pure8
