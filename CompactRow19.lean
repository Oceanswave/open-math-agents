import CompactPure
namespace PrimeFourthUniversal.Compact.Row19
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 19 3819727)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 19 3819727,0)] (build 19 3819727)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 19<(terminal [(guard 19 3819727,0)] (build 19 3819727)).length ∧ 3819727≤base 19+(slot (terminal [(guard 19 3819727,0)] (build 19 3819727)) 19).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (3819727-base 19) (answerWord (build 19 3819727) 19 (3819727-base 19))=n} := ⟨1550834,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count35 : missed 35=2268893 := by
  have enough (offset : ℕ) : 19<(terminal [(guard 19 3819727,0)] (build 19 3819727)).length ∧
      3819727+offset≤base 19+offset+(slot (terminal [(guard 19 3819727,0)] (build 19 3819727)) 19).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=35) (k:=19) (b:=3819727) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper19
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count116 : missed 116=2268893 := by
  have enough (offset : ℕ) : 19<(terminal [(guard 19 3819727,0)] (build 19 3819727)).length ∧
      3819727+offset≤base 19+offset+(slot (terminal [(guard 19 3819727,0)] (build 19 3819727)) 19).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=116) (k:=19) (b:=3819727) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper19
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count180 : missed 180=2268895 := by
  have enough (offset : ℕ) : 19<(terminal [(guard 19 3819727,0)] (build 19 3819727)).length ∧
      3819727+offset≤base 19+offset+(slot (terminal [(guard 19 3819727,0)] (build 19 3819727)) 19).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=180) (k:=19) (b:=3819727) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper19
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row19
