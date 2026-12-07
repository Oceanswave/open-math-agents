import CompactPure
namespace PrimeFourthUniversal.Compact.Row38
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 38 87484457)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 38 87484457,0)] (build 38 87484457)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 38<(terminal [(guard 38 87484457,0)] (build 38 87484457)).length ∧ 87484457≤base 38+(slot (terminal [(guard 38 87484457,0)] (build 38 87484457)) 38).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (87484457-base 38) (answerWord (build 38 87484457) 38 (87484457-base 38))=n} := ⟨35192295,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count54 : missed 54=52292162 := by
  have enough (offset : ℕ) : 38<(terminal [(guard 38 87484457,0)] (build 38 87484457)).length ∧
      87484457+offset≤base 38+offset+(slot (terminal [(guard 38 87484457,0)] (build 38 87484457)) 38).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=54) (k:=38) (b:=87484457) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper38
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count135 : missed 135=52292162 := by
  have enough (offset : ℕ) : 38<(terminal [(guard 38 87484457,0)] (build 38 87484457)).length ∧
      87484457+offset≤base 38+offset+(slot (terminal [(guard 38 87484457,0)] (build 38 87484457)) 38).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=135) (k:=38) (b:=87484457) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper38
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count199 : missed 199=52292164 := by
  have enough (offset : ℕ) : 38<(terminal [(guard 38 87484457,0)] (build 38 87484457)).length ∧
      87484457+offset≤base 38+offset+(slot (terminal [(guard 38 87484457,0)] (build 38 87484457)) 38).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=199) (k:=38) (b:=87484457) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper38
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row38
