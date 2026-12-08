import CompactPure
namespace PrimeFourthUniversal.Compact.Row17
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 17 2625876)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 17 2625876,0)] (build 17 2625876)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 17<(terminal [(guard 17 2625876,0)] (build 17 2625876)).length ∧ 2625876≤base 17+(slot (terminal [(guard 17 2625876,0)] (build 17 2625876)) 17).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (2625876-base 17) (answerWord (build 17 2625876) 17 (2625876-base 17))=n} := ⟨1111907,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count33 : missed 33=1513969 := by
  have enough (offset : ℕ) : 17<(terminal [(guard 17 2625876,0)] (build 17 2625876)).length ∧
      2625876+offset≤base 17+offset+(slot (terminal [(guard 17 2625876,0)] (build 17 2625876)) 17).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=33) (k:=17) (b:=2625876) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper17
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count114 : missed 114=1513969 := by
  have enough (offset : ℕ) : 17<(terminal [(guard 17 2625876,0)] (build 17 2625876)).length ∧
      2625876+offset≤base 17+offset+(slot (terminal [(guard 17 2625876,0)] (build 17 2625876)) 17).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=114) (k:=17) (b:=2625876) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper17
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count178 : missed 178=1513971 := by
  have enough (offset : ℕ) : 17<(terminal [(guard 17 2625876,0)] (build 17 2625876)).length ∧
      2625876+offset≤base 17+offset+(slot (terminal [(guard 17 2625876,0)] (build 17 2625876)) 17).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=178) (k:=17) (b:=2625876) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper17
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row17
