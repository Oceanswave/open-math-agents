import CompactPure
namespace PrimeFourthUniversal.Compact.Row37
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 37 76025880)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 37 76025880,0)] (build 37 76025880)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 37<(terminal [(guard 37 76025880,0)] (build 37 76025880)).length ∧ 76025880≤base 37+(slot (terminal [(guard 37 76025880,0)] (build 37 76025880)) 37).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (76025880-base 37) (answerWord (build 37 76025880) 37 (76025880-base 37))=n} := ⟨30195371,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count53 : missed 53=45830509 := by
  have enough (offset : ℕ) : 37<(terminal [(guard 37 76025880,0)] (build 37 76025880)).length ∧
      76025880+offset≤base 37+offset+(slot (terminal [(guard 37 76025880,0)] (build 37 76025880)) 37).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=53) (k:=37) (b:=76025880) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper37
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count134 : missed 134=45830509 := by
  have enough (offset : ℕ) : 37<(terminal [(guard 37 76025880,0)] (build 37 76025880)).length ∧
      76025880+offset≤base 37+offset+(slot (terminal [(guard 37 76025880,0)] (build 37 76025880)) 37).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=134) (k:=37) (b:=76025880) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper37
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count198 : missed 198=45830511 := by
  have enough (offset : ℕ) : 37<(terminal [(guard 37 76025880,0)] (build 37 76025880)).length ∧
      76025880+offset≤base 37+offset+(slot (terminal [(guard 37 76025880,0)] (build 37 76025880)) 37).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=198) (k:=37) (b:=76025880) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper37
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row37
