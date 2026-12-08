import CompactPure
namespace PrimeFourthUniversal.Compact.Row23
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 23 7595736)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 23 7595736,0)] (build 23 7595736)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 23<(terminal [(guard 23 7595736,0)] (build 23 7595736)).length ∧ 7595736≤base 23+(slot (terminal [(guard 23 7595736,0)] (build 23 7595736)) 23).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (7595736-base 23) (answerWord (build 23 7595736) 23 (7595736-base 23))=n} := ⟨2542055,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count39 : missed 39=5053681 := by
  have enough (offset : ℕ) : 23<(terminal [(guard 23 7595736,0)] (build 23 7595736)).length ∧
      7595736+offset≤base 23+offset+(slot (terminal [(guard 23 7595736,0)] (build 23 7595736)) 23).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=39) (k:=23) (b:=7595736) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper23
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count120 : missed 120=5053681 := by
  have enough (offset : ℕ) : 23<(terminal [(guard 23 7595736,0)] (build 23 7595736)).length ∧
      7595736+offset≤base 23+offset+(slot (terminal [(guard 23 7595736,0)] (build 23 7595736)) 23).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=120) (k:=23) (b:=7595736) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper23
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count184 : missed 184=5053683 := by
  have enough (offset : ℕ) : 23<(terminal [(guard 23 7595736,0)] (build 23 7595736)).length ∧
      7595736+offset≤base 23+offset+(slot (terminal [(guard 23 7595736,0)] (build 23 7595736)) 23).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=184) (k:=23) (b:=7595736) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper23
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row23
