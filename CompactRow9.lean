import CompactPure
namespace PrimeFourthUniversal.Compact.Row9
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 9 35911354)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 9 35911354,0)] (build 9 35911354)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 9<(terminal [(guard 9 35911354,0)] (build 9 35911354)).length ∧ 35911354≤base 9+(slot (terminal [(guard 9 35911354,0)] (build 9 35911354)) 9).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (35911354-base 9) (answerWord (build 9 35911354) 9 (35911354-base 9))=n} := ⟨35416245,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count90 : missed 90=495109 := by
  have enough (offset : ℕ) : 9<(terminal [(guard 9 35911354,0)] (build 9 35911354)).length ∧
      35911354+offset≤base 9+offset+(slot (terminal [(guard 9 35911354,0)] (build 9 35911354)) 9).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=90) (k:=9) (b:=35911354) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper9
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count154 : missed 154=495111 := by
  have enough (offset : ℕ) : 9<(terminal [(guard 9 35911354,0)] (build 9 35911354)).length ∧
      35911354+offset≤base 9+offset+(slot (terminal [(guard 9 35911354,0)] (build 9 35911354)) 9).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=154) (k:=9) (b:=35911354) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper9
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count235 : missed 235=495111 := by
  have enough (offset : ℕ) : 9<(terminal [(guard 9 35911354,0)] (build 9 35911354)).length ∧
      35911354+offset≤base 9+offset+(slot (terminal [(guard 9 35911354,0)] (build 9 35911354)) 9).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=235) (k:=9) (b:=35911354) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper9
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row9
