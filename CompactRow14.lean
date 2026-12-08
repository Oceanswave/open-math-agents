import CompactPure
namespace PrimeFourthUniversal.Compact.Row14
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 14 1737921)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 14 1737921,0)] (build 14 1737921)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 14<(terminal [(guard 14 1737921,0)] (build 14 1737921)).length ∧ 1737921≤base 14+(slot (terminal [(guard 14 1737921,0)] (build 14 1737921)) 14).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (1737921-base 14) (answerWord (build 14 1737921) 14 (1737921-base 14))=n} := ⟨902455,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count30 : missed 30=835466 := by
  have enough (offset : ℕ) : 14<(terminal [(guard 14 1737921,0)] (build 14 1737921)).length ∧
      1737921+offset≤base 14+offset+(slot (terminal [(guard 14 1737921,0)] (build 14 1737921)) 14).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=30) (k:=14) (b:=1737921) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper14
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count95 : missed 95=835466 := by
  have enough (offset : ℕ) : 14<(terminal [(guard 14 1737921,0)] (build 14 1737921)).length ∧
      1737921+offset≤base 14+offset+(slot (terminal [(guard 14 1737921,0)] (build 14 1737921)) 14).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=95) (k:=14) (b:=1737921) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper14
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count111 : missed 111=835466 := by
  have enough (offset : ℕ) : 14<(terminal [(guard 14 1737921,0)] (build 14 1737921)).length ∧
      1737921+offset≤base 14+offset+(slot (terminal [(guard 14 1737921,0)] (build 14 1737921)) 14).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=111) (k:=14) (b:=1737921) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper14
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count159 : missed 159=835468 := by
  have enough (offset : ℕ) : 14<(terminal [(guard 14 1737921,0)] (build 14 1737921)).length ∧
      1737921+offset≤base 14+offset+(slot (terminal [(guard 14 1737921,0)] (build 14 1737921)) 14).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=159) (k:=14) (b:=1737921) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper14
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count175 : missed 175=835468 := by
  have enough (offset : ℕ) : 14<(terminal [(guard 14 1737921,0)] (build 14 1737921)).length ∧
      1737921+offset≤base 14+offset+(slot (terminal [(guard 14 1737921,0)] (build 14 1737921)) 14).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=175) (k:=14) (b:=1737921) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper14
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row14
