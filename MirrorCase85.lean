import SplitExact
import Mirror77
namespace PrimeFourthUniversal.Cross.Mirror85
open PrimeFourthCover PrimeFourthWide
set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
private def cert4 : certified 4 1307673851 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
private def cert69 : certified 69 1307673851 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 25000000 in
def firstPop : {n : ℕ // ones 864950318 (firstPart 4 864950318 442723533)=n} := ⟨5667761,by decide +kernel⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 25000000 in
def lastPop : {n : ℕ // ones 442723533 (lastPart 4 69 1307673851 864950318 442723533)=n} := ⟨178045507,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count85 : missed 85=1123960583 := by
  have e := counted (r:=85) cert4 cert69 (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (fun q h limit => PrimeFourthCover.Mirror.upper69 q h (by omega))
  have join := components (k:=69) (s:=864950318) (w:=442723533) (by decide) (by decide) (by decide) (by decide) (by decide) cert4
  rw [join,firstPop.property,lastPop.property] at e
  exact e
end PrimeFourthUniversal.Cross.Mirror85
