import CompactPure
namespace PrimeFourthUniversal.Compact.Row25
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 25 10198523)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 25 10198523,0)] (build 25 10198523)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 25<(terminal [(guard 25 10198523,0)] (build 25 10198523)).length ∧ 10198523≤base 25+(slot (terminal [(guard 25 10198523,0)] (build 25 10198523)) 25).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (10198523-base 25) (answerWord (build 25 10198523) 25 (10198523-base 25))=n} := ⟨2873816,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count41 : missed 41=7324707 := by
  have enough (offset : ℕ) : 25<(terminal [(guard 25 10198523,0)] (build 25 10198523)).length ∧
      10198523+offset≤base 25+offset+(slot (terminal [(guard 25 10198523,0)] (build 25 10198523)) 25).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=41) (k:=25) (b:=10198523) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper25
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count122 : missed 122=7324707 := by
  have enough (offset : ℕ) : 25<(terminal [(guard 25 10198523,0)] (build 25 10198523)).length ∧
      10198523+offset≤base 25+offset+(slot (terminal [(guard 25 10198523,0)] (build 25 10198523)) 25).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=122) (k:=25) (b:=10198523) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper25
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count186 : missed 186=7324709 := by
  have enough (offset : ℕ) : 25<(terminal [(guard 25 10198523,0)] (build 25 10198523)).length ∧
      10198523+offset≤base 25+offset+(slot (terminal [(guard 25 10198523,0)] (build 25 10198523)) 25).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=186) (k:=25) (b:=10198523) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper25
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row25
