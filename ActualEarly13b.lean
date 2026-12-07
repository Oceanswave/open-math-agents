import EarlySemantic
import Thin87x13b
namespace PrimeFourthUniversal.Cross.EarlySemantic
open Split87
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 40000 in
theorem slice13b : hits 1237808493 30945212=28067354 := by
  have c6 : certified 6 1268753705 := by decide +kernel
  have c71 : certified 71 1268753705 := by decide +kernel
  have eq:=high_count (s:=1237808493) (w:=30945212) (b:=1268753705) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) c6 c71
  exact eq.trans thin13b.property
end PrimeFourthUniversal.Cross.EarlySemantic
