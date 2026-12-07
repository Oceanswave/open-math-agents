import CompactPure
namespace PrimeFourthUniversal.Compact.Row31
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 31 27808395)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 31 27808395,0)] (build 31 27808395)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 31<(terminal [(guard 31 27808395,0)] (build 31 27808395)).length ∧ 27808395≤base 31+(slot (terminal [(guard 31 27808395,0)] (build 31 27808395)) 31).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (27808395-base 31) (answerWord (build 31 27808395) 31 (27808395-base 31))=n} := ⟨8129386,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count47 : missed 47=19679009 := by
  have enough (offset : ℕ) : 31<(terminal [(guard 31 27808395,0)] (build 31 27808395)).length ∧
      27808395+offset≤base 31+offset+(slot (terminal [(guard 31 27808395,0)] (build 31 27808395)) 31).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=47) (k:=31) (b:=27808395) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper31
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count128 : missed 128=19679009 := by
  have enough (offset : ℕ) : 31<(terminal [(guard 31 27808395,0)] (build 31 27808395)).length ∧
      27808395+offset≤base 31+offset+(slot (terminal [(guard 31 27808395,0)] (build 31 27808395)) 31).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=128) (k:=31) (b:=27808395) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper31
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count192 : missed 192=19679011 := by
  have enough (offset : ℕ) : 31<(terminal [(guard 31 27808395,0)] (build 31 27808395)).length ∧
      27808395+offset≤base 31+offset+(slot (terminal [(guard 31 27808395,0)] (build 31 27808395)) 31).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=192) (k:=31) (b:=27808395) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper31
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row31
