import CompactPure
namespace PrimeFourthUniversal.Compact.Row11
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 11 1796974)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 11 1796974,0)] (build 11 1796974)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 11<(terminal [(guard 11 1796974,0)] (build 11 1796974)).length ∧ 1796974≤base 11+(slot (terminal [(guard 11 1796974,0)] (build 11 1796974)) 11).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (1796974-base 11) (answerWord (build 11 1796974) 11 (1796974-base 11))=n} := ⟨1291613,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count27 : missed 27=505361 := by
  have enough (offset : ℕ) : 11<(terminal [(guard 11 1796974,0)] (build 11 1796974)).length ∧
      1796974+offset≤base 11+offset+(slot (terminal [(guard 11 1796974,0)] (build 11 1796974)) 11).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=27) (k:=11) (b:=1796974) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper11
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count92 : missed 92=505361 := by
  have enough (offset : ℕ) : 11<(terminal [(guard 11 1796974,0)] (build 11 1796974)).length ∧
      1796974+offset≤base 11+offset+(slot (terminal [(guard 11 1796974,0)] (build 11 1796974)) 11).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=92) (k:=11) (b:=1796974) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper11
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count108 : missed 108=505361 := by
  have enough (offset : ℕ) : 11<(terminal [(guard 11 1796974,0)] (build 11 1796974)).length ∧
      1796974+offset≤base 11+offset+(slot (terminal [(guard 11 1796974,0)] (build 11 1796974)) 11).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=108) (k:=11) (b:=1796974) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper11
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count156 : missed 156=505363 := by
  have enough (offset : ℕ) : 11<(terminal [(guard 11 1796974,0)] (build 11 1796974)).length ∧
      1796974+offset≤base 11+offset+(slot (terminal [(guard 11 1796974,0)] (build 11 1796974)) 11).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=156) (k:=11) (b:=1796974) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper11
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count172 : missed 172=505363 := by
  have enough (offset : ℕ) : 11<(terminal [(guard 11 1796974,0)] (build 11 1796974)).length ∧
      1796974+offset≤base 11+offset+(slot (terminal [(guard 11 1796974,0)] (build 11 1796974)) 11).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=172) (k:=11) (b:=1796974) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper11
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count237 : missed 237=505363 := by
  have enough (offset : ℕ) : 11<(terminal [(guard 11 1796974,0)] (build 11 1796974)).length ∧
      1796974+offset≤base 11+offset+(slot (terminal [(guard 11 1796974,0)] (build 11 1796974)) 11).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=237) (k:=11) (b:=1796974) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper11
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row11
