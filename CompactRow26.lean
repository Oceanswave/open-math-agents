import CompactPure
namespace PrimeFourthUniversal.Compact.Row26
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 26 11975044)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 26 11975044,0)] (build 26 11975044)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 26<(terminal [(guard 26 11975044,0)] (build 26 11975044)).length ∧ 11975044≤base 26+(slot (terminal [(guard 26 11975044,0)] (build 26 11975044)) 26).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (11975044-base 26) (answerWord (build 26 11975044) 26 (11975044-base 26))=n} := ⟨3228791,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count42 : missed 42=8746253 := by
  have enough (offset : ℕ) : 26<(terminal [(guard 26 11975044,0)] (build 26 11975044)).length ∧
      11975044+offset≤base 26+offset+(slot (terminal [(guard 26 11975044,0)] (build 26 11975044)) 26).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=42) (k:=26) (b:=11975044) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper26
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count123 : missed 123=8746253 := by
  have enough (offset : ℕ) : 26<(terminal [(guard 26 11975044,0)] (build 26 11975044)).length ∧
      11975044+offset≤base 26+offset+(slot (terminal [(guard 26 11975044,0)] (build 26 11975044)) 26).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=123) (k:=26) (b:=11975044) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper26
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count187 : missed 187=8746255 := by
  have enough (offset : ℕ) : 26<(terminal [(guard 26 11975044,0)] (build 26 11975044)).length ∧
      11975044+offset≤base 26+offset+(slot (terminal [(guard 26 11975044,0)] (build 26 11975044)) 26).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=187) (k:=26) (b:=11975044) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper26
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row26
