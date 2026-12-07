import EarlySemantic
import Thin87x14a
namespace PrimeFourthUniversal.Cross.EarlySemantic
open Split87
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 40000 in
theorem slice14a : hits 1299698918 30945212=29344315 := by
  have c6 : certified 6 1330644130 := by decide +kernel
  have c71 : certified 71 1330644130 := by decide +kernel
  have eq:=high_count (s:=1299698918) (w:=30945212) (b:=1330644130) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) c6 c71
  exact eq.trans thin14a.property
end PrimeFourthUniversal.Cross.EarlySemantic
