import EarlySemantic
import Thin87x11
namespace PrimeFourthUniversal.Cross.EarlySemantic
open Split87
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 40000 in
theorem slice11 : hits 1021192007 92835637=83238399 := by
  have c6 : certified 6 1114027644 := by decide +kernel
  have c71 : certified 71 1114027644 := by decide +kernel
  have eq:=high_count (s:=1021192007) (w:=92835637) (b:=1114027644) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) c6 c71
  exact eq.trans thin11.property
end PrimeFourthUniversal.Cross.EarlySemantic
