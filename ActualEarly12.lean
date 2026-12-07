import EarlySemantic
import Thin87x12
namespace PrimeFourthUniversal.Cross.EarlySemantic
open Split87
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 40000 in
theorem slice12 : hits 1114027644 92835637=83380898 := by
  have c6 : certified 6 1206863281 := by decide +kernel
  have c71 : certified 71 1206863281 := by decide +kernel
  have eq:=high_count (s:=1114027644) (w:=92835637) (b:=1206863281) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) c6 c71
  exact eq.trans thin12.property
end PrimeFourthUniversal.Cross.EarlySemantic
