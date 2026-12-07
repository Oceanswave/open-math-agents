import SplitExact
namespace PrimeFourthUniversal.Cross.Split81
open PrimeFourthCover PrimeFourthWide
set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
private def cert0 : certified 0 1132227194 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
private def cert65 : certified 65 1132227194 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 25000000 in
def firstPop : {n : ℕ // ones 608818960 (firstPart 0 608818960 523408234)=n} := ⟨1,by decide +kernel⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 25000000 in
def lastPop : {n : ℕ // ones 523408234 (lastPart 0 65 1132227194 608818960 523408234)=n} := ⟨311490668,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count81 : missed 81=820736525 := by
  have e := counted (r:=81) cert0 cert65 (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (fun q h limit => Grow.upper65 q h (by omega))
  have join := components (k:=65) (s:=608818960) (w:=523408234) (by decide) (by decide) (by decide) (by decide) (by decide) cert0
  rw [join,firstPop.property,lastPop.property] at e
  exact e
end PrimeFourthUniversal.Cross.Split81
