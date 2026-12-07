import EarlySemantic
import Thin87x13a
namespace PrimeFourthUniversal.Cross.EarlySemantic
open Split87
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 40000 in
theorem slice13a : hits 1206863281 30945212=27930509 := by
  have c6 : certified 6 1237808493 := by decide +kernel
  have c71 : certified 71 1237808493 := by decide +kernel
  have eq:=high_count (s:=1206863281) (w:=30945212) (b:=1237808493) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) c6 c71
  exact eq.trans thin13a.property
end PrimeFourthUniversal.Cross.EarlySemantic
