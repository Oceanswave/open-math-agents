import CompactPure
namespace PrimeFourthUniversal.Compact.Row32
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 32 33589595)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 32 33589595,0)] (build 32 33589595)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 32<(terminal [(guard 32 33589595,0)] (build 32 33589595)).length ∧ 33589595≤base 32+(slot (terminal [(guard 32 33589595,0)] (build 32 33589595)) 32).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (33589595-base 32) (answerWord (build 32 33589595) 32 (33589595-base 32))=n} := ⟨10762837,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count48 : missed 48=22826758 := by
  have enough (offset : ℕ) : 32<(terminal [(guard 32 33589595,0)] (build 32 33589595)).length ∧
      33589595+offset≤base 32+offset+(slot (terminal [(guard 32 33589595,0)] (build 32 33589595)) 32).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=48) (k:=32) (b:=33589595) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper32
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count129 : missed 129=22826758 := by
  have enough (offset : ℕ) : 32<(terminal [(guard 32 33589595,0)] (build 32 33589595)).length ∧
      33589595+offset≤base 32+offset+(slot (terminal [(guard 32 33589595,0)] (build 32 33589595)) 32).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=129) (k:=32) (b:=33589595) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper32
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count193 : missed 193=22826760 := by
  have enough (offset : ℕ) : 32<(terminal [(guard 32 33589595,0)] (build 32 33589595)).length ∧
      33589595+offset≤base 32+offset+(slot (terminal [(guard 32 33589595,0)] (build 32 33589595)) 32).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=193) (k:=32) (b:=33589595) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper32
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row32
