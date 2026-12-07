import CompactPure
namespace PrimeFourthUniversal.Compact.Row30
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def al : compatible 75 base 1 inputs (build 30 22837521)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def valid : validChain [(guard 30 22837521,0)] (build 30 22837521)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private def fits : 30<(terminal [(guard 30 22837521,0)] (build 30 22837521)).length ∧ 22837521≤base 30+(slot (terminal [(guard 30 22837521,0)] (build 30 22837521)) 30).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (22837521-base 30) (answerWord (build 30 22837521) 30 (22837521-base 30))=n} := ⟨5942190,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count46 : missed 46=16895331 := by
  have enough (offset : ℕ) : 30<(terminal [(guard 30 22837521,0)] (build 30 22837521)).length ∧
      22837521+offset≤base 30+offset+(slot (terminal [(guard 30 22837521,0)] (build 30 22837521)) 30).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=46) (k:=30) (b:=22837521) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper30
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count127 : missed 127=16895331 := by
  have enough (offset : ℕ) : 30<(terminal [(guard 30 22837521,0)] (build 30 22837521)).length ∧
      22837521+offset≤base 30+offset+(slot (terminal [(guard 30 22837521,0)] (build 30 22837521)) 30).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=127) (k:=30) (b:=22837521) (h:=0) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide) Grow.upper30
  rw [pop.property] at e
  exact e
set_option maxRecDepth 16000 in
theorem count191 : missed 191=16895333 := by
  have enough (offset : ℕ) : 30<(terminal [(guard 30 22837521,0)] (build 30 22837521)).length ∧
      22837521+offset≤base 30+offset+(slot (terminal [(guard 30 22837521,0)] (build 30 22837521)) 30).1 :=
    ⟨fits.1,by have := fits.2; omega⟩
  have e := single (r:=191) (k:=30) (b:=22837521) (h:=2) (by decide) al valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide) Grow.upper30
  rw [pop.property] at e
  exact e
end PrimeFourthUniversal.Compact.Row30
