import CompactPure
namespace PrimeFourthUniversal.Compact.Row16
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 16 2258117)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 16 2258117,0)] (build 16 2258117)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 16<(terminal [(guard 16 2258117,0)] (build 16 2258117)).length ∧ 2258117≤base 16+(slot (terminal [(guard 16 2258117,0)] (build 16 2258117)) 16).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (2258117-base 16) (answerWord (build 16 2258117) 16 (2258117-base 16))=n} := ⟨1018371,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count32 : missed 32=1239746 := by
  have enough (offset : ℕ) : 16<(terminal [(guard 16 2258117,0)] (build 16 2258117)).length ∧
      2258117+offset≤base 16+offset+(slot (terminal [(guard 16 2258117,0)] (build 16 2258117)) 16).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=32) (k:=16) (b:=2258117) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper16
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count113 : missed 113=1239746 := by
  have enough (offset : ℕ) : 16<(terminal [(guard 16 2258117,0)] (build 16 2258117)).length ∧
      2258117+offset≤base 16+offset+(slot (terminal [(guard 16 2258117,0)] (build 16 2258117)) 16).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=113) (k:=16) (b:=2258117) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper16
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count177 : missed 177=1239748 := by
  have enough (offset : ℕ) : 16<(terminal [(guard 16 2258117,0)] (build 16 2258117)).length ∧
      2258117+offset≤base 16+offset+(slot (terminal [(guard 16 2258117,0)] (build 16 2258117)) 16).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=177) (k:=16) (b:=2258117) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper16
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row16
