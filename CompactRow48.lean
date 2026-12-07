import CompactPure
namespace PrimeFourthUniversal.Compact.Row48
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 48 231592050)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 48 231592050,0)] (build 48 231592050)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 48<(terminal [(guard 48 231592050,0)] (build 48 231592050)).length ∧ 231592050≤base 48+(slot (terminal [(guard 48 231592050,0)] (build 48 231592050)) 48).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (231592050-base 48) (answerWord (build 48 231592050) 48 (231592050-base 48))=n} := ⟨64011301,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count64 : missed 64=167580749 := by
  have enough (offset : ℕ) : 48<(terminal [(guard 48 231592050,0)] (build 48 231592050)).length ∧
      231592050+offset≤base 48+offset+(slot (terminal [(guard 48 231592050,0)] (build 48 231592050)) 48).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=64) (k:=48) (b:=231592050) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper48
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count209 : missed 209=167580751 := by
  have enough (offset : ℕ) : 48<(terminal [(guard 48 231592050,0)] (build 48 231592050)).length ∧
      231592050+offset≤base 48+offset+(slot (terminal [(guard 48 231592050,0)] (build 48 231592050)) 48).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=209) (k:=48) (b:=231592050) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper48
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row48
