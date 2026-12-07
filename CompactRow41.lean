import CompactPure
namespace PrimeFourthUniversal.Compact.Row41
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 41 127415735)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 41 127415735,0)] (build 41 127415735)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 41<(terminal [(guard 41 127415735,0)] (build 41 127415735)).length ∧ 127415735≤base 41+(slot (terminal [(guard 41 127415735,0)] (build 41 127415735)) 41).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (127415735-base 41) (answerWord (build 41 127415735) 41 (127415735-base 41))=n} := ⟨51109318,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count57 : missed 57=76306417 := by
  have enough (offset : ℕ) : 41<(terminal [(guard 41 127415735,0)] (build 41 127415735)).length ∧
      127415735+offset≤base 41+offset+(slot (terminal [(guard 41 127415735,0)] (build 41 127415735)) 41).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=57) (k:=41) (b:=127415735) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper41
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count138 : missed 138=76306417 := by
  have enough (offset : ℕ) : 41<(terminal [(guard 41 127415735,0)] (build 41 127415735)).length ∧
      127415735+offset≤base 41+offset+(slot (terminal [(guard 41 127415735,0)] (build 41 127415735)) 41).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=138) (k:=41) (b:=127415735) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper41
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count202 : missed 202=76306419 := by
  have enough (offset : ℕ) : 41<(terminal [(guard 41 127415735,0)] (build 41 127415735)).length ∧
      127415735+offset≤base 41+offset+(slot (terminal [(guard 41 127415735,0)] (build 41 127415735)) 41).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=202) (k:=41) (b:=127415735) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper41
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row41
