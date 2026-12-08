import CompactPure
namespace PrimeFourthUniversal.Compact.Row20
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 20 4550860)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 20 4550860,0)] (build 20 4550860)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 20<(terminal [(guard 20 4550860,0)] (build 20 4550860)).length ∧ 4550860≤base 20+(slot (terminal [(guard 20 4550860,0)] (build 20 4550860)) 20).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (4550860-base 20) (answerWord (build 20 4550860) 20 (4550860-base 20))=n} := ⟨1763219,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count36 : missed 36=2787641 := by
  have enough (offset : ℕ) : 20<(terminal [(guard 20 4550860,0)] (build 20 4550860)).length ∧
      4550860+offset≤base 20+offset+(slot (terminal [(guard 20 4550860,0)] (build 20 4550860)) 20).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=36) (k:=20) (b:=4550860) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper20
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count117 : missed 117=2787641 := by
  have enough (offset : ℕ) : 20<(terminal [(guard 20 4550860,0)] (build 20 4550860)).length ∧
      4550860+offset≤base 20+offset+(slot (terminal [(guard 20 4550860,0)] (build 20 4550860)) 20).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=117) (k:=20) (b:=4550860) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper20
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count181 : missed 181=2787643 := by
  have enough (offset : ℕ) : 20<(terminal [(guard 20 4550860,0)] (build 20 4550860)).length ∧
      4550860+offset≤base 20+offset+(slot (terminal [(guard 20 4550860,0)] (build 20 4550860)) 20).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=181) (k:=20) (b:=4550860) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper20
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row20
