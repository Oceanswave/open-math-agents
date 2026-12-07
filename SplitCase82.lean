import SplitExact
namespace PrimeFourthUniversal.Cross.Split82
open PrimeFourthCover PrimeFourthWide
set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
private def cert1 : certified 1 1235729681 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
private def cert66 : certified 66 1235729681 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 25000000 in
def firstPop : {n : ℕ // ones 669228657 (firstPart 1 669228657 566501024)=n} := ⟨112,by decide +kernel⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 25000000 in
def lastPop : {n : ℕ // ones 566501024 (lastPart 1 66 1235729681 669228657 566501024)=n} := ⟨344812772,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count82 : missed 82=890916797 := by
  have e := counted (r:=82) cert1 cert66 (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (fun q h limit => Grow.upper66 q h (by omega))
  have join := components (k:=66) (s:=669228657) (w:=566501024) (by decide) (by decide) (by decide) (by decide) (by decide) cert1
  rw [join,firstPop.property,lastPop.property] at e
  exact e
end PrimeFourthUniversal.Cross.Split82
