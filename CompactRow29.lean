import CompactPure
namespace PrimeFourthUniversal.Compact.Row29
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 29 19087753)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 29 19087753,0)] (build 29 19087753)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 29<(terminal [(guard 29 19087753,0)] (build 29 19087753)).length ∧ 19087753≤base 29+(slot (terminal [(guard 29 19087753,0)] (build 29 19087753)) 29).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (19087753-base 29) (answerWord (build 29 19087753) 29 (19087753-base 29))=n} := ⟨4650337,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count45 : missed 45=14437416 := by
  have enough (offset : ℕ) : 29<(terminal [(guard 29 19087753,0)] (build 29 19087753)).length ∧
      19087753+offset≤base 29+offset+(slot (terminal [(guard 29 19087753,0)] (build 29 19087753)) 29).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=45) (k:=29) (b:=19087753) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper29
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count126 : missed 126=14437416 := by
  have enough (offset : ℕ) : 29<(terminal [(guard 29 19087753,0)] (build 29 19087753)).length ∧
      19087753+offset≤base 29+offset+(slot (terminal [(guard 29 19087753,0)] (build 29 19087753)) 29).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=126) (k:=29) (b:=19087753) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper29
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count190 : missed 190=14437418 := by
  have enough (offset : ℕ) : 29<(terminal [(guard 29 19087753,0)] (build 29 19087753)).length ∧
      19087753+offset≤base 29+offset+(slot (terminal [(guard 29 19087753,0)] (build 29 19087753)) 29).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=190) (k:=29) (b:=19087753) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper29
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row29
