import CompactPure
namespace PrimeFourthUniversal.Compact.Row42
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 42 143953760)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 42 143953760,0)] (build 42 143953760)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 42<(terminal [(guard 42 143953760,0)] (build 42 143953760)).length ∧ 143953760≤base 42+(slot (terminal [(guard 42 143953760,0)] (build 42 143953760)) 42).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (143953760-base 42) (answerWord (build 42 143953760) 42 (143953760-base 42))=n} := ⟨57904895,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count58 : missed 58=86048865 := by
  have enough (offset : ℕ) : 42<(terminal [(guard 42 143953760,0)] (build 42 143953760)).length ∧
      143953760+offset≤base 42+offset+(slot (terminal [(guard 42 143953760,0)] (build 42 143953760)) 42).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=58) (k:=42) (b:=143953760) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper42
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count139 : missed 139=86048865 := by
  have enough (offset : ℕ) : 42<(terminal [(guard 42 143953760,0)] (build 42 143953760)).length ∧
      143953760+offset≤base 42+offset+(slot (terminal [(guard 42 143953760,0)] (build 42 143953760)) 42).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=139) (k:=42) (b:=143953760) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper42
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count203 : missed 203=86048867 := by
  have enough (offset : ℕ) : 42<(terminal [(guard 42 143953760,0)] (build 42 143953760)).length ∧
      143953760+offset≤base 42+offset+(slot (terminal [(guard 42 143953760,0)] (build 42 143953760)) 42).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=203) (k:=42) (b:=143953760) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper42
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row42
