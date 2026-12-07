import CompactPure
namespace PrimeFourthUniversal.Compact.Row39
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 39 99764855)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 39 99764855,0)] (build 39 99764855)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 39<(terminal [(guard 39 99764855,0)] (build 39 99764855)).length ∧ 99764855≤base 39+(slot (terminal [(guard 39 99764855,0)] (build 39 99764855)) 39).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (99764855-base 39) (answerWord (build 39 99764855) 39 (99764855-base 39))=n} := ⟨40274913,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count55 : missed 55=59489942 := by
  have enough (offset : ℕ) : 39<(terminal [(guard 39 99764855,0)] (build 39 99764855)).length ∧
      99764855+offset≤base 39+offset+(slot (terminal [(guard 39 99764855,0)] (build 39 99764855)) 39).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=55) (k:=39) (b:=99764855) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper39
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count136 : missed 136=59489942 := by
  have enough (offset : ℕ) : 39<(terminal [(guard 39 99764855,0)] (build 39 99764855)).length ∧
      99764855+offset≤base 39+offset+(slot (terminal [(guard 39 99764855,0)] (build 39 99764855)) 39).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=136) (k:=39) (b:=99764855) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper39
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count200 : missed 200=59489944 := by
  have enough (offset : ℕ) : 39<(terminal [(guard 39 99764855,0)] (build 39 99764855)).length ∧
      99764855+offset≤base 39+offset+(slot (terminal [(guard 39 99764855,0)] (build 39 99764855)) 39).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=200) (k:=39) (b:=99764855) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper39
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row39
