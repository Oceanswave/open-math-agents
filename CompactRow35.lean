import CompactPure
namespace PrimeFourthUniversal.Compact.Row35
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 35 54658333)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 35 54658333,0)] (build 35 54658333)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 35<(terminal [(guard 35 54658333,0)] (build 35 54658333)).length ∧ 54658333≤base 35+(slot (terminal [(guard 35 54658333,0)] (build 35 54658333)) 35).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (54658333-base 35) (answerWord (build 35 54658333) 35 (54658333-base 35))=n} := ⟨19730737,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count51 : missed 51=34927596 := by
  have enough (offset : ℕ) : 35<(terminal [(guard 35 54658333,0)] (build 35 54658333)).length ∧
      54658333+offset≤base 35+offset+(slot (terminal [(guard 35 54658333,0)] (build 35 54658333)) 35).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=51) (k:=35) (b:=54658333) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper35
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count132 : missed 132=34927596 := by
  have enough (offset : ℕ) : 35<(terminal [(guard 35 54658333,0)] (build 35 54658333)).length ∧
      54658333+offset≤base 35+offset+(slot (terminal [(guard 35 54658333,0)] (build 35 54658333)) 35).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=132) (k:=35) (b:=54658333) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper35
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count196 : missed 196=34927598 := by
  have enough (offset : ℕ) : 35<(terminal [(guard 35 54658333,0)] (build 35 54658333)).length ∧
      54658333+offset≤base 35+offset+(slot (terminal [(guard 35 54658333,0)] (build 35 54658333)) 35).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=196) (k:=35) (b:=54658333) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper35
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row35
