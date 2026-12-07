import CompactPure
namespace PrimeFourthUniversal.Compact.Row36
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 36 64962389)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 36 64962389,0)] (build 36 64962389)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 36<(terminal [(guard 36 64962389,0)] (build 36 64962389)).length ∧ 64962389≤base 36+(slot (terminal [(guard 36 64962389,0)] (build 36 64962389)) 36).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (64962389-base 36) (answerWord (build 36 64962389) 36 (64962389-base 36))=n} := ⟨24907142,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count52 : missed 52=40055247 := by
  have enough (offset : ℕ) : 36<(terminal [(guard 36 64962389,0)] (build 36 64962389)).length ∧
      64962389+offset≤base 36+offset+(slot (terminal [(guard 36 64962389,0)] (build 36 64962389)) 36).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=52) (k:=36) (b:=64962389) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper36
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count133 : missed 133=40055247 := by
  have enough (offset : ℕ) : 36<(terminal [(guard 36 64962389,0)] (build 36 64962389)).length ∧
      64962389+offset≤base 36+offset+(slot (terminal [(guard 36 64962389,0)] (build 36 64962389)) 36).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=133) (k:=36) (b:=64962389) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper36
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count197 : missed 197=40055249 := by
  have enough (offset : ℕ) : 36<(terminal [(guard 36 64962389,0)] (build 36 64962389)).length ∧
      64962389+offset≤base 36+offset+(slot (terminal [(guard 36 64962389,0)] (build 36 64962389)) 36).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=197) (k:=36) (b:=64962389) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper36
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row36
