import SplitExact
import Mirror76
namespace PrimeFourthUniversal.Cross.Mirror84
open PrimeFourthCover PrimeFourthWide
set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
private def cert3 : certified 3 1212276240 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
private def cert68 : certified 68 1212276240 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 25000000 in
def firstPop : {n : ℕ // ones 795740684 (firstPart 3 795740684 416535556)=n} := ⟨216781,by decide +kernel⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 25000000 in
def lastPop : {n : ℕ // ones 416535556 (lastPart 3 68 1212276240 795740684 416535556)=n} := ⟨166420897,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count84 : missed 84=1045638562 := by
  have e := counted (r:=84) cert3 cert68 (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (fun q h limit => PrimeFourthCover.Mirror.upper68 q h (by omega))
  have join := components (k:=68) (s:=795740684) (w:=416535556) (by decide) (by decide) (by decide) (by decide) (by decide) cert3
  rw [join,firstPop.property,lastPop.property] at e
  exact e
end PrimeFourthUniversal.Cross.Mirror84
