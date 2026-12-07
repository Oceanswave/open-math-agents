import LoA86
import LoB86
import HiPop86
namespace PrimeFourthUniversal.Cross.Split86
open PrimeFourthCover PrimeFourthWide
set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
private def cert5 : certified 5 1417710524 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
private def cert70 : certified 70 1417710524 := by decide +kernel
set_option maxRecDepth 16000 in
theorem count86 : missed 86=1076230561 := by
  have e := counted (r:=86) cert5 cert70 (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (fun q h limit => by omega)
  have join := components (k:=70) (s:=940538346) (w:=477172178) (by decide) (by decide) (by decide) (by decide) (by decide) cert5
  have split := first_split (j:=5) (s:=940538346) (w:=477172178) (u:=470269173) (v:=470269173) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [join,split,popA.property,popB.property,lastPop.property] at e
  exact e
end PrimeFourthUniversal.Cross.Split86
