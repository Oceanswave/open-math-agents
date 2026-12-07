import CompactPure
namespace PrimeFourthUniversal.Compact.Row45
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 45 162771074)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 45 162771074,0)] (build 45 162771074)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 45<(terminal [(guard 45 162771074,0)] (build 45 162771074)).length ∧ 162771074≤base 45+(slot (terminal [(guard 45 162771074,0)] (build 45 162771074)) 45).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (162771074-base 45) (answerWord (build 45 162771074) 45 (162771074-base 45))=n} := ⟨41342502,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count61 : missed 61=121428572 := by
  have enough (offset : ℕ) : 45<(terminal [(guard 45 162771074,0)] (build 45 162771074)).length ∧
      162771074+offset≤base 45+offset+(slot (terminal [(guard 45 162771074,0)] (build 45 162771074)) 45).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=61) (k:=45) (b:=162771074) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper45
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count142 : missed 142=121428572 := by
  have enough (offset : ℕ) : 45<(terminal [(guard 45 162771074,0)] (build 45 162771074)).length ∧
      162771074+offset≤base 45+offset+(slot (terminal [(guard 45 162771074,0)] (build 45 162771074)) 45).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=142) (k:=45) (b:=162771074) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper45
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count206 : missed 206=121428574 := by
  have enough (offset : ℕ) : 45<(terminal [(guard 45 162771074,0)] (build 45 162771074)).length ∧
      162771074+offset≤base 45+offset+(slot (terminal [(guard 45 162771074,0)] (build 45 162771074)) 45).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=206) (k:=45) (b:=162771074) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper45
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row45
