import CompactPure
namespace PrimeFourthUniversal.Compact.Row46
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 46 184588217)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 46 184588217,0)] (build 46 184588217)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 46<(terminal [(guard 46 184588217,0)] (build 46 184588217)).length ∧ 184588217≤base 46+(slot (terminal [(guard 46 184588217,0)] (build 46 184588217)) 46).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (184588217-base 46) (answerWord (build 46 184588217) 46 (184588217-base 46))=n} := ⟨49080371,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count62 : missed 62=135507846 := by
  have enough (offset : ℕ) : 46<(terminal [(guard 46 184588217,0)] (build 46 184588217)).length ∧
      184588217+offset≤base 46+offset+(slot (terminal [(guard 46 184588217,0)] (build 46 184588217)) 46).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=62) (k:=46) (b:=184588217) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper46
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count143 : missed 143=135507846 := by
  have enough (offset : ℕ) : 46<(terminal [(guard 46 184588217,0)] (build 46 184588217)).length ∧
      184588217+offset≤base 46+offset+(slot (terminal [(guard 46 184588217,0)] (build 46 184588217)) 46).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=143) (k:=46) (b:=184588217) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper46
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count207 : missed 207=135507848 := by
  have enough (offset : ℕ) : 46<(terminal [(guard 46 184588217,0)] (build 46 184588217)).length ∧
      184588217+offset≤base 46+offset+(slot (terminal [(guard 46 184588217,0)] (build 46 184588217)) 46).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=207) (k:=46) (b:=184588217) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper46
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row46
