import SplitExact
namespace PrimeFourthUniversal.Cross.Split83
open PrimeFourthCover PrimeFourthWide
set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
private def cert2 : certified 2 1343467021 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
private def cert67 : certified 67 1343467021 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 25000000 in
def firstPop : {n : ℕ // ones 731043172 (firstPart 2 731043172 612423849)=n} := ⟨6097,by decide +kernel⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 25000000 in
def lastPop : {n : ℕ // ones 612423849 (lastPart 2 67 1343467021 731043172 612423849)=n} := ⟨377569705,by decide +kernel⟩
set_option maxRecDepth 16000 in
theorem count83 : missed 83=965891219 := by
  have e := counted (r:=83) cert2 cert67 (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (fun q h limit => Grow.upper67 q h (by omega))
  have join := components (k:=67) (s:=731043172) (w:=612423849) (by decide) (by decide) (by decide) (by decide) (by decide) cert2
  rw [join,firstPop.property,lastPop.property] at e
  exact e
end PrimeFourthUniversal.Cross.Split83
