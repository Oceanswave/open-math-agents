import CompactPure
namespace PrimeFourthUniversal.Compact.Row51
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 51 315005126)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 51 315005126,0)] (build 51 315005126)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 51<(terminal [(guard 51 315005126,0)] (build 51 315005126)).length ∧ 315005126≤base 51+(slot (terminal [(guard 51 315005126,0)] (build 51 315005126)) 51).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (315005126-base 51) (answerWord (build 51 315005126) 51 (315005126-base 51))=n} := ⟨87611073,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count67 : missed 67=227394053 := by
  have enough (offset : ℕ) : 51<(terminal [(guard 51 315005126,0)] (build 51 315005126)).length ∧
      315005126+offset≤base 51+offset+(slot (terminal [(guard 51 315005126,0)] (build 51 315005126)) 51).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=67) (k:=51) (b:=315005126) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper51
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count212 : missed 212=227394055 := by
  have enough (offset : ℕ) : 51<(terminal [(guard 51 315005126,0)] (build 51 315005126)).length ∧
      315005126+offset≤base 51+offset+(slot (terminal [(guard 51 315005126,0)] (build 51 315005126)) 51).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=212) (k:=51) (b:=315005126) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper51
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row51
