import CompactPure
namespace PrimeFourthUniversal.Compact.Row10
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 10 2094317)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 10 2094317,0)] (build 10 2094317)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 10<(terminal [(guard 10 2094317,0)] (build 10 2094317)).length ∧ 2094317≤base 10+(slot (terminal [(guard 10 2094317,0)] (build 10 2094317)) 10).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (2094317-base 10) (answerWord (build 10 2094317) 10 (2094317-base 10))=n} := ⟨1626715,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count26 : missed 26=467602 := by
  have enough (offset : ℕ) : 10<(terminal [(guard 10 2094317,0)] (build 10 2094317)).length ∧
      2094317+offset≤base 10+offset+(slot (terminal [(guard 10 2094317,0)] (build 10 2094317)) 10).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=26) (k:=10) (b:=2094317) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper10
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count91 : missed 91=467602 := by
  have enough (offset : ℕ) : 10<(terminal [(guard 10 2094317,0)] (build 10 2094317)).length ∧
      2094317+offset≤base 10+offset+(slot (terminal [(guard 10 2094317,0)] (build 10 2094317)) 10).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=91) (k:=10) (b:=2094317) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper10
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count107 : missed 107=467602 := by
  have enough (offset : ℕ) : 10<(terminal [(guard 10 2094317,0)] (build 10 2094317)).length ∧
      2094317+offset≤base 10+offset+(slot (terminal [(guard 10 2094317,0)] (build 10 2094317)) 10).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=107) (k:=10) (b:=2094317) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper10
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count155 : missed 155=467604 := by
  have enough (offset : ℕ) : 10<(terminal [(guard 10 2094317,0)] (build 10 2094317)).length ∧
      2094317+offset≤base 10+offset+(slot (terminal [(guard 10 2094317,0)] (build 10 2094317)) 10).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=155) (k:=10) (b:=2094317) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper10
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count171 : missed 171=467604 := by
  have enough (offset : ℕ) : 10<(terminal [(guard 10 2094317,0)] (build 10 2094317)).length ∧
      2094317+offset≤base 10+offset+(slot (terminal [(guard 10 2094317,0)] (build 10 2094317)) 10).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=171) (k:=10) (b:=2094317) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper10
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count236 : missed 236=467604 := by
  have enough (offset : ℕ) : 10<(terminal [(guard 10 2094317,0)] (build 10 2094317)).length ∧
      2094317+offset≤base 10+offset+(slot (terminal [(guard 10 2094317,0)] (build 10 2094317)) 10).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=236) (k:=10) (b:=2094317) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper10
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row10
