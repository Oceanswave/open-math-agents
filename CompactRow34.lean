import CompactPure
namespace PrimeFourthUniversal.Compact.Row34
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 34 46399502)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 34 46399502,0)] (build 34 46399502)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 34<(terminal [(guard 34 46399502,0)] (build 34 46399502)).length ∧ 46399502≤base 34+(slot (terminal [(guard 34 46399502,0)] (build 34 46399502)) 34).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (46399502-base 34) (answerWord (build 34 46399502) 34 (46399502-base 34))=n} := ⟨16007267,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count50 : missed 50=30392235 := by
  have enough (offset : ℕ) : 34<(terminal [(guard 34 46399502,0)] (build 34 46399502)).length ∧
      46399502+offset≤base 34+offset+(slot (terminal [(guard 34 46399502,0)] (build 34 46399502)) 34).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=50) (k:=34) (b:=46399502) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper34
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count131 : missed 131=30392235 := by
  have enough (offset : ℕ) : 34<(terminal [(guard 34 46399502,0)] (build 34 46399502)).length ∧
      46399502+offset≤base 34+offset+(slot (terminal [(guard 34 46399502,0)] (build 34 46399502)) 34).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=131) (k:=34) (b:=46399502) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper34
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count195 : missed 195=30392237 := by
  have enough (offset : ℕ) : 34<(terminal [(guard 34 46399502,0)] (build 34 46399502)).length ∧
      46399502+offset≤base 34+offset+(slot (terminal [(guard 34 46399502,0)] (build 34 46399502)) 34).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=195) (k:=34) (b:=46399502) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper34
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row34
