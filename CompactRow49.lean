import CompactPure
namespace PrimeFourthUniversal.Compact.Row49
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 49 257570548)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 49 257570548,0)] (build 49 257570548)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 49<(terminal [(guard 49 257570548,0)] (build 49 257570548)).length ∧ 257570548≤base 49+(slot (terminal [(guard 49 257570548,0)] (build 49 257570548)) 49).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (257570548-base 49) (answerWord (build 49 257570548) 49 (257570548-base 49))=n} := ⟨71760033,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count65 : missed 65=185810515 := by
  have enough (offset : ℕ) : 49<(terminal [(guard 49 257570548,0)] (build 49 257570548)).length ∧
      257570548+offset≤base 49+offset+(slot (terminal [(guard 49 257570548,0)] (build 49 257570548)) 49).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=65) (k:=49) (b:=257570548) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper49
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count210 : missed 210=185810517 := by
  have enough (offset : ℕ) : 49<(terminal [(guard 49 257570548,0)] (build 49 257570548)).length ∧
      257570548+offset≤base 49+offset+(slot (terminal [(guard 49 257570548,0)] (build 49 257570548)) 49).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=210) (k:=49) (b:=257570548) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper49
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row49
