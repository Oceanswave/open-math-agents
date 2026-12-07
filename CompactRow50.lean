import CompactPure
namespace PrimeFourthUniversal.Compact.Row50
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 50 284296581)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 50 284296581,0)] (build 50 284296581)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 50<(terminal [(guard 50 284296581,0)] (build 50 284296581)).length ∧ 284296581≤base 50+(slot (terminal [(guard 50 284296581,0)] (build 50 284296581)) 50).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (284296581-base 50) (answerWord (build 50 284296581) 50 (284296581-base 50))=n} := ⟨78605673,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count66 : missed 66=205690908 := by
  have enough (offset : ℕ) : 50<(terminal [(guard 50 284296581,0)] (build 50 284296581)).length ∧
      284296581+offset≤base 50+offset+(slot (terminal [(guard 50 284296581,0)] (build 50 284296581)) 50).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=66) (k:=50) (b:=284296581) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper50
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count211 : missed 211=205690910 := by
  have enough (offset : ℕ) : 50<(terminal [(guard 50 284296581,0)] (build 50 284296581)).length ∧
      284296581+offset≤base 50+offset+(slot (terminal [(guard 50 284296581,0)] (build 50 284296581)) 50).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=211) (k:=50) (b:=284296581) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper50
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row50
