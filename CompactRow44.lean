import CompactPure
namespace PrimeFourthUniversal.Compact.Row44
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 44 182065514)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 44 182065514,0)] (build 44 182065514)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 44<(terminal [(guard 44 182065514,0)] (build 44 182065514)).length ∧ 182065514≤base 44+(slot (terminal [(guard 44 182065514,0)] (build 44 182065514)) 44).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (182065514-base 44) (answerWord (build 44 182065514) 44 (182065514-base 44))=n} := ⟨73528108,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count60 : missed 60=108537406 := by
  have enough (offset : ℕ) : 44<(terminal [(guard 44 182065514,0)] (build 44 182065514)).length ∧
      182065514+offset≤base 44+offset+(slot (terminal [(guard 44 182065514,0)] (build 44 182065514)) 44).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=60) (k:=44) (b:=182065514) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper44
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count141 : missed 141=108537406 := by
  have enough (offset : ℕ) : 44<(terminal [(guard 44 182065514,0)] (build 44 182065514)).length ∧
      182065514+offset≤base 44+offset+(slot (terminal [(guard 44 182065514,0)] (build 44 182065514)) 44).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=141) (k:=44) (b:=182065514) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper44
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count205 : missed 205=108537408 := by
  have enough (offset : ℕ) : 44<(terminal [(guard 44 182065514,0)] (build 44 182065514)).length ∧
      182065514+offset≤base 44+offset+(slot (terminal [(guard 44 182065514,0)] (build 44 182065514)) 44).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=205) (k:=44) (b:=182065514) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper44
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row44
