import EarlySemantic
import Thin87x13c
namespace PrimeFourthUniversal.Cross.EarlySemantic
open Split87
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 40000 in
theorem slice13c : hits 1268753705 30945213=28594918 := by
  have c6 : certified 6 1299698918 := by decide +kernel
  have c71 : certified 71 1299698918 := by decide +kernel
  have eq:=high_count (s:=1268753705) (w:=30945213) (b:=1299698918) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) c6 c71
  exact eq.trans thin13c.property
end PrimeFourthUniversal.Cross.EarlySemantic
