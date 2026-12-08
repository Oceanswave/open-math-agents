import CompactPure
namespace PrimeFourthUniversal.Compact.Row18
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 18 3211149)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 18 3211149,0)] (build 18 3211149)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 18<(terminal [(guard 18 3211149,0)] (build 18 3211149)).length ∧ 3211149≤base 18+(slot (terminal [(guard 18 3211149,0)] (build 18 3211149)) 18).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (3211149-base 18) (answerWord (build 18 3211149) 18 (3211149-base 18))=n} := ⟨1360105,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count34 : missed 34=1851044 := by
  have enough (offset : ℕ) : 18<(terminal [(guard 18 3211149,0)] (build 18 3211149)).length ∧
      3211149+offset≤base 18+offset+(slot (terminal [(guard 18 3211149,0)] (build 18 3211149)) 18).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=34) (k:=18) (b:=3211149) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper18
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count115 : missed 115=1851044 := by
  have enough (offset : ℕ) : 18<(terminal [(guard 18 3211149,0)] (build 18 3211149)).length ∧
      3211149+offset≤base 18+offset+(slot (terminal [(guard 18 3211149,0)] (build 18 3211149)) 18).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=115) (k:=18) (b:=3211149) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper18
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count179 : missed 179=1851046 := by
  have enough (offset : ℕ) : 18<(terminal [(guard 18 3211149,0)] (build 18 3211149)).length ∧
      3211149+offset≤base 18+offset+(slot (terminal [(guard 18 3211149,0)] (build 18 3211149)) 18).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=179) (k:=18) (b:=3211149) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper18
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row18
