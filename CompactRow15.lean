import CompactPure
namespace PrimeFourthUniversal.Compact.Row15
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 15 2020438)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 15 2020438,0)] (build 15 2020438)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 15<(terminal [(guard 15 2020438,0)] (build 15 2020438)).length ∧ 2020438≤base 15+(slot (terminal [(guard 15 2020438,0)] (build 15 2020438)) 15).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (2020438-base 15) (answerWord (build 15 2020438) 15 (2020438-base 15))=n} := ⟨1004284,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count31 : missed 31=1016154 := by
  have enough (offset : ℕ) : 15<(terminal [(guard 15 2020438,0)] (build 15 2020438)).length ∧
      2020438+offset≤base 15+offset+(slot (terminal [(guard 15 2020438,0)] (build 15 2020438)) 15).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=31) (k:=15) (b:=2020438) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper15
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count96 : missed 96=1016154 := by
  have enough (offset : ℕ) : 15<(terminal [(guard 15 2020438,0)] (build 15 2020438)).length ∧
      2020438+offset≤base 15+offset+(slot (terminal [(guard 15 2020438,0)] (build 15 2020438)) 15).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=96) (k:=15) (b:=2020438) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper15
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count112 : missed 112=1016154 := by
  have enough (offset : ℕ) : 15<(terminal [(guard 15 2020438,0)] (build 15 2020438)).length ∧
      2020438+offset≤base 15+offset+(slot (terminal [(guard 15 2020438,0)] (build 15 2020438)) 15).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=112) (k:=15) (b:=2020438) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper15
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count160 : missed 160=1016156 := by
  have enough (offset : ℕ) : 15<(terminal [(guard 15 2020438,0)] (build 15 2020438)).length ∧
      2020438+offset≤base 15+offset+(slot (terminal [(guard 15 2020438,0)] (build 15 2020438)) 15).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=160) (k:=15) (b:=2020438) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper15
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count176 : missed 176=1016156 := by
  have enough (offset : ℕ) : 15<(terminal [(guard 15 2020438,0)] (build 15 2020438)).length ∧
      2020438+offset≤base 15+offset+(slot (terminal [(guard 15 2020438,0)] (build 15 2020438)) 15).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=176) (k:=15) (b:=2020438) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper15
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row15
