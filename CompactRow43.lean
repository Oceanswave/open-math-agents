import CompactPure
namespace PrimeFourthUniversal.Compact.Row43
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 43 162130720)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 43 162130720,0)] (build 43 162130720)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 43<(terminal [(guard 43 162130720,0)] (build 43 162130720)).length ∧ 162130720≤base 43+(slot (terminal [(guard 43 162130720,0)] (build 43 162130720)) 43).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (162130720-base 43) (answerWord (build 43 162130720) 43 (162130720-base 43))=n} := ⟨65363364,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count59 : missed 59=96767356 := by
  have enough (offset : ℕ) : 43<(terminal [(guard 43 162130720,0)] (build 43 162130720)).length ∧
      162130720+offset≤base 43+offset+(slot (terminal [(guard 43 162130720,0)] (build 43 162130720)) 43).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=59) (k:=43) (b:=162130720) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper43
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count140 : missed 140=96767356 := by
  have enough (offset : ℕ) : 43<(terminal [(guard 43 162130720,0)] (build 43 162130720)).length ∧
      162130720+offset≤base 43+offset+(slot (terminal [(guard 43 162130720,0)] (build 43 162130720)) 43).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=140) (k:=43) (b:=162130720) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper43
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count204 : missed 204=96767358 := by
  have enough (offset : ℕ) : 43<(terminal [(guard 43 162130720,0)] (build 43 162130720)).length ∧
      162130720+offset≤base 43+offset+(slot (terminal [(guard 43 162130720,0)] (build 43 162130720)) 43).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=204) (k:=43) (b:=162130720) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper43
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row43
