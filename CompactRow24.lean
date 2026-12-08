import CompactPure
namespace PrimeFourthUniversal.Compact.Row24
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 24 8837457)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 24 8837457,0)] (build 24 8837457)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 24<(terminal [(guard 24 8837457,0)] (build 24 8837457)).length ∧ 8837457≤base 24+(slot (terminal [(guard 24 8837457,0)] (build 24 8837457)) 24).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (8837457-base 24) (answerWord (build 24 8837457) 24 (8837457-base 24))=n} := ⟨2735240,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count40 : missed 40=6102217 := by
  have enough (offset : ℕ) : 24<(terminal [(guard 24 8837457,0)] (build 24 8837457)).length ∧
      8837457+offset≤base 24+offset+(slot (terminal [(guard 24 8837457,0)] (build 24 8837457)) 24).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=40) (k:=24) (b:=8837457) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper24
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count121 : missed 121=6102217 := by
  have enough (offset : ℕ) : 24<(terminal [(guard 24 8837457,0)] (build 24 8837457)).length ∧
      8837457+offset≤base 24+offset+(slot (terminal [(guard 24 8837457,0)] (build 24 8837457)) 24).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=121) (k:=24) (b:=8837457) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper24
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count185 : missed 185=6102219 := by
  have enough (offset : ℕ) : 24<(terminal [(guard 24 8837457,0)] (build 24 8837457)).length ∧
      8837457+offset≤base 24+offset+(slot (terminal [(guard 24 8837457,0)] (build 24 8837457)) 24).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=185) (k:=24) (b:=8837457) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper24
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row24
