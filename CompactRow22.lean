import CompactPure
namespace PrimeFourthUniversal.Compact.Row22
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 22 6470462)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 22 6470462,0)] (build 22 6470462)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 22<(terminal [(guard 22 6470462,0)] (build 22 6470462)).length ∧ 6470462≤base 22+(slot (terminal [(guard 22 6470462,0)] (build 22 6470462)) 22).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (6470462-base 22) (answerWord (build 22 6470462) 22 (6470462-base 22))=n} := ⟨2308638,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count38 : missed 38=4161824 := by
  have enough (offset : ℕ) : 22<(terminal [(guard 22 6470462,0)] (build 22 6470462)).length ∧
      6470462+offset≤base 22+offset+(slot (terminal [(guard 22 6470462,0)] (build 22 6470462)) 22).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=38) (k:=22) (b:=6470462) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper22
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count119 : missed 119=4161824 := by
  have enough (offset : ℕ) : 22<(terminal [(guard 22 6470462,0)] (build 22 6470462)).length ∧
      6470462+offset≤base 22+offset+(slot (terminal [(guard 22 6470462,0)] (build 22 6470462)) 22).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=119) (k:=22) (b:=6470462) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper22
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count183 : missed 183=4161826 := by
  have enough (offset : ℕ) : 22<(terminal [(guard 22 6470462,0)] (build 22 6470462)).length ∧
      6470462+offset≤base 22+offset+(slot (terminal [(guard 22 6470462,0)] (build 22 6470462)) 22).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=183) (k:=22) (b:=6470462) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper22
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row22
