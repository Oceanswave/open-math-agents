import CompactPure
namespace PrimeFourthUniversal.Compact.Row12
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 12 1664574)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 12 1664574,0)] (build 12 1664574)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 12<(terminal [(guard 12 1664574,0)] (build 12 1664574)).length ∧ 1664574≤base 12+(slot (terminal [(guard 12 1664574,0)] (build 12 1664574)) 12).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (1664574-base 12) (answerWord (build 12 1664574) 12 (1664574-base 12))=n} := ⟨1082710,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count28 : missed 28=581864 := by
  have enough (offset : ℕ) : 12<(terminal [(guard 12 1664574,0)] (build 12 1664574)).length ∧
      1664574+offset≤base 12+offset+(slot (terminal [(guard 12 1664574,0)] (build 12 1664574)) 12).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=28) (k:=12) (b:=1664574) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper12
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count93 : missed 93=581864 := by
  have enough (offset : ℕ) : 12<(terminal [(guard 12 1664574,0)] (build 12 1664574)).length ∧
      1664574+offset≤base 12+offset+(slot (terminal [(guard 12 1664574,0)] (build 12 1664574)) 12).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=93) (k:=12) (b:=1664574) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper12
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count109 : missed 109=581864 := by
  have enough (offset : ℕ) : 12<(terminal [(guard 12 1664574,0)] (build 12 1664574)).length ∧
      1664574+offset≤base 12+offset+(slot (terminal [(guard 12 1664574,0)] (build 12 1664574)) 12).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=109) (k:=12) (b:=1664574) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper12
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count157 : missed 157=581866 := by
  have enough (offset : ℕ) : 12<(terminal [(guard 12 1664574,0)] (build 12 1664574)).length ∧
      1664574+offset≤base 12+offset+(slot (terminal [(guard 12 1664574,0)] (build 12 1664574)) 12).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=157) (k:=12) (b:=1664574) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper12
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count173 : missed 173=581866 := by
  have enough (offset : ℕ) : 12<(terminal [(guard 12 1664574,0)] (build 12 1664574)).length ∧
      1664574+offset≤base 12+offset+(slot (terminal [(guard 12 1664574,0)] (build 12 1664574)) 12).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=173) (k:=12) (b:=1664574) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper12
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count238 : missed 238=581866 := by
  have enough (offset : ℕ) : 12<(terminal [(guard 12 1664574,0)] (build 12 1664574)).length ∧
      1664574+offset≤base 12+offset+(slot (terminal [(guard 12 1664574,0)] (build 12 1664574)) 12).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=238) (k:=12) (b:=1664574) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper12
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row12
