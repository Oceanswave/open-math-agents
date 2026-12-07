import CompactPure
namespace PrimeFourthUniversal.Compact.Row28
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 28 16392152)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 28 16392152,0)] (build 28 16392152)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 28<(terminal [(guard 28 16392152,0)] (build 28 16392152)).length ∧ 16392152≤base 28+(slot (terminal [(guard 28 16392152,0)] (build 28 16392152)) 28).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (16392152-base 28) (answerWord (build 28 16392152) 28 (16392152-base 28))=n} := ⟨4114346,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count44 : missed 44=12277806 := by
  have enough (offset : ℕ) : 28<(terminal [(guard 28 16392152,0)] (build 28 16392152)).length ∧
      16392152+offset≤base 28+offset+(slot (terminal [(guard 28 16392152,0)] (build 28 16392152)) 28).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=44) (k:=28) (b:=16392152) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper28
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count125 : missed 125=12277806 := by
  have enough (offset : ℕ) : 28<(terminal [(guard 28 16392152,0)] (build 28 16392152)).length ∧
      16392152+offset≤base 28+offset+(slot (terminal [(guard 28 16392152,0)] (build 28 16392152)) 28).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=125) (k:=28) (b:=16392152) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper28
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count189 : missed 189=12277808 := by
  have enough (offset : ℕ) : 28<(terminal [(guard 28 16392152,0)] (build 28 16392152)).length ∧
      16392152+offset≤base 28+offset+(slot (terminal [(guard 28 16392152,0)] (build 28 16392152)) 28).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=189) (k:=28) (b:=16392152) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper28
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row28
