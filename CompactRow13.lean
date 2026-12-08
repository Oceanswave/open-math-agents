import CompactPure
namespace PrimeFourthUniversal.Compact.Row13
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 13 1625470)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 13 1625470,0)] (build 13 1625470)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 13<(terminal [(guard 13 1625470,0)] (build 13 1625470)).length ∧ 1625470≤base 13+(slot (terminal [(guard 13 1625470,0)] (build 13 1625470)) 13).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (1625470-base 13) (answerWord (build 13 1625470) 13 (1625470-base 13))=n} := ⟨933516,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count29 : missed 29=691954 := by
  have enough (offset : ℕ) : 13<(terminal [(guard 13 1625470,0)] (build 13 1625470)).length ∧
      1625470+offset≤base 13+offset+(slot (terminal [(guard 13 1625470,0)] (build 13 1625470)) 13).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=29) (k:=13) (b:=1625470) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper13
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count94 : missed 94=691954 := by
  have enough (offset : ℕ) : 13<(terminal [(guard 13 1625470,0)] (build 13 1625470)).length ∧
      1625470+offset≤base 13+offset+(slot (terminal [(guard 13 1625470,0)] (build 13 1625470)) 13).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=94) (k:=13) (b:=1625470) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper13
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count110 : missed 110=691954 := by
  have enough (offset : ℕ) : 13<(terminal [(guard 13 1625470,0)] (build 13 1625470)).length ∧
      1625470+offset≤base 13+offset+(slot (terminal [(guard 13 1625470,0)] (build 13 1625470)) 13).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=110) (k:=13) (b:=1625470) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper13
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count158 : missed 158=691956 := by
  have enough (offset : ℕ) : 13<(terminal [(guard 13 1625470,0)] (build 13 1625470)).length ∧
      1625470+offset≤base 13+offset+(slot (terminal [(guard 13 1625470,0)] (build 13 1625470)) 13).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=158) (k:=13) (b:=1625470) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper13
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count174 : missed 174=691956 := by
  have enough (offset : ℕ) : 13<(terminal [(guard 13 1625470,0)] (build 13 1625470)).length ∧
      1625470+offset≤base 13+offset+(slot (terminal [(guard 13 1625470,0)] (build 13 1625470)) 13).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=174) (k:=13) (b:=1625470) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper13
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count239 : missed 239=691956 := by
  have enough (offset : ℕ) : 13<(terminal [(guard 13 1625470,0)] (build 13 1625470)).length ∧
      1625470+offset≤base 13+offset+(slot (terminal [(guard 13 1625470,0)] (build 13 1625470)) 13).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=239) (k:=13) (b:=1625470) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper13
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row13
