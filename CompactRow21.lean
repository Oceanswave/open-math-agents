import CompactPure
namespace PrimeFourthUniversal.Compact.Row21
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 21 5247412)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 21 5247412,0)] (build 21 5247412)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 21<(terminal [(guard 21 5247412,0)] (build 21 5247412)).length ∧ 5247412≤base 21+(slot (terminal [(guard 21 5247412,0)] (build 21 5247412)) 21).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (5247412-base 21) (answerWord (build 21 5247412) 21 (5247412-base 21))=n} := ⟨1832944,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count37 : missed 37=3414468 := by
  have enough (offset : ℕ) : 21<(terminal [(guard 21 5247412,0)] (build 21 5247412)).length ∧
      5247412+offset≤base 21+offset+(slot (terminal [(guard 21 5247412,0)] (build 21 5247412)) 21).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=37) (k:=21) (b:=5247412) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper21
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count118 : missed 118=3414468 := by
  have enough (offset : ℕ) : 21<(terminal [(guard 21 5247412,0)] (build 21 5247412)).length ∧
      5247412+offset≤base 21+offset+(slot (terminal [(guard 21 5247412,0)] (build 21 5247412)) 21).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=118) (k:=21) (b:=5247412) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper21
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count182 : missed 182=3414470 := by
  have enough (offset : ℕ) : 21<(terminal [(guard 21 5247412,0)] (build 21 5247412)).length ∧
      5247412+offset≤base 21+offset+(slot (terminal [(guard 21 5247412,0)] (build 21 5247412)) 21).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=182) (k:=21) (b:=5247412) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper21
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row21
