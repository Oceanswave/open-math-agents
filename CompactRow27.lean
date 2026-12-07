import CompactPure
namespace PrimeFourthUniversal.Compact.Row27
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 27 14091985)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 27 14091985,0)] (build 27 14091985)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 27<(terminal [(guard 27 14091985,0)] (build 27 14091985)).length ∧ 14091985≤base 27+(slot (terminal [(guard 27 14091985,0)] (build 27 14091985)) 27).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (14091985-base 27) (answerWord (build 27 14091985) 27 (14091985-base 27))=n} := ⟨3701822,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count43 : missed 43=10390163 := by
  have enough (offset : ℕ) : 27<(terminal [(guard 27 14091985,0)] (build 27 14091985)).length ∧
      14091985+offset≤base 27+offset+(slot (terminal [(guard 27 14091985,0)] (build 27 14091985)) 27).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=43) (k:=27) (b:=14091985) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper27
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count124 : missed 124=10390163 := by
  have enough (offset : ℕ) : 27<(terminal [(guard 27 14091985,0)] (build 27 14091985)).length ∧
      14091985+offset≤base 27+offset+(slot (terminal [(guard 27 14091985,0)] (build 27 14091985)) 27).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=124) (k:=27) (b:=14091985) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper27
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count188 : missed 188=10390165 := by
  have enough (offset : ℕ) : 27<(terminal [(guard 27 14091985,0)] (build 27 14091985)).length ∧
      14091985+offset≤base 27+offset+(slot (terminal [(guard 27 14091985,0)] (build 27 14091985)) 27).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=188) (k:=27) (b:=14091985) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper27
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row27
