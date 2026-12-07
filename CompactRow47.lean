import CompactPure
namespace PrimeFourthUniversal.Compact.Row47
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 47 207061469)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 47 207061469,0)] (build 47 207061469)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 47<(terminal [(guard 47 207061469,0)] (build 47 207061469)).length ∧ 207061469≤base 47+(slot (terminal [(guard 47 207061469,0)] (build 47 207061469)) 47).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (207061469-base 47) (answerWord (build 47 207061469) 47 (207061469-base 47))=n} := ⟨56206407,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count63 : missed 63=150855062 := by
  have enough (offset : ℕ) : 47<(terminal [(guard 47 207061469,0)] (build 47 207061469)).length ∧
      207061469+offset≤base 47+offset+(slot (terminal [(guard 47 207061469,0)] (build 47 207061469)) 47).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=63) (k:=47) (b:=207061469) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper47
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count144 : missed 144=150855062 := by
  have enough (offset : ℕ) : 47<(terminal [(guard 47 207061469,0)] (build 47 207061469)).length ∧
      207061469+offset≤base 47+offset+(slot (terminal [(guard 47 207061469,0)] (build 47 207061469)) 47).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=144) (k:=47) (b:=207061469) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper47
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count208 : missed 208=150855064 := by
  have enough (offset : ℕ) : 47<(terminal [(guard 47 207061469,0)] (build 47 207061469)).length ∧
      207061469+offset≤base 47+offset+(slot (terminal [(guard 47 207061469,0)] (build 47 207061469)) 47).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=208) (k:=47) (b:=207061469) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper47
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row47
