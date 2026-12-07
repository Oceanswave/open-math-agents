import CompactPure
namespace PrimeFourthUniversal.Compact.Row33
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 33 39865172)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 33 39865172,0)] (build 33 39865172)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 33<(terminal [(guard 33 39865172,0)] (build 33 39865172)).length ∧ 39865172≤base 33+(slot (terminal [(guard 33 39865172,0)] (build 33 39865172)) 33).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (39865172-base 33) (answerWord (build 33 39865172) 33 (39865172-base 33))=n} := ⟨13486469,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count49 : missed 49=26378703 := by
  have enough (offset : ℕ) : 33<(terminal [(guard 33 39865172,0)] (build 33 39865172)).length ∧
      39865172+offset≤base 33+offset+(slot (terminal [(guard 33 39865172,0)] (build 33 39865172)) 33).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=49) (k:=33) (b:=39865172) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper33
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count130 : missed 130=26378703 := by
  have enough (offset : ℕ) : 33<(terminal [(guard 33 39865172,0)] (build 33 39865172)).length ∧
      39865172+offset≤base 33+offset+(slot (terminal [(guard 33 39865172,0)] (build 33 39865172)) 33).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=130) (k:=33) (b:=39865172) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper33
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count194 : missed 194=26378705 := by
  have enough (offset : ℕ) : 33<(terminal [(guard 33 39865172,0)] (build 33 39865172)).length ∧
      39865172+offset≤base 33+offset+(slot (terminal [(guard 33 39865172,0)] (build 33 39865172)) 33).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=194) (k:=33) (b:=39865172) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper33
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row33
