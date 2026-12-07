import CompactPure
namespace PrimeFourthUniversal.Compact.Row40
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 40 113359891)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 40 113359891,0)] (build 40 113359891)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 40<(terminal [(guard 40 113359891,0)] (build 40 113359891)).length ∧ 113359891≤base 40+(slot (terminal [(guard 40 113359891,0)] (build 40 113359891)) 40).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (113359891-base 40) (answerWord (build 40 113359891) 40 (113359891-base 40))=n} := ⟨45885835,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count56 : missed 56=67474056 := by
  have enough (offset : ℕ) : 40<(terminal [(guard 40 113359891,0)] (build 40 113359891)).length ∧
      113359891+offset≤base 40+offset+(slot (terminal [(guard 40 113359891,0)] (build 40 113359891)) 40).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=56) (k:=40) (b:=113359891) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper40
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count137 : missed 137=67474056 := by
  have enough (offset : ℕ) : 40<(terminal [(guard 40 113359891,0)] (build 40 113359891)).length ∧
      113359891+offset≤base 40+offset+(slot (terminal [(guard 40 113359891,0)] (build 40 113359891)) 40).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=137) (k:=40) (b:=113359891) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper40
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count201 : missed 201=67474058 := by
  have enough (offset : ℕ) : 40<(terminal [(guard 40 113359891,0)] (build 40 113359891)).length ∧
      113359891+offset≤base 40+offset+(slot (terminal [(guard 40 113359891,0)] (build 40 113359891)) 40).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=201) (k:=40) (b:=113359891) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper40
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row40
