import RepProjection
import Local6q2Correct
import Local71q2Correct
import LocalPop2
namespace PrimeFourthUniversal.Cross.Split87
open Net Net.Local Finset
open scoped Classical
set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem actual2 : ((range 6697415).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(1330644130+(13*i+2))+87))).card=6682928 := by
  calc
    _ = _ := Segment.class_count (M:=13) (L:=1330644130) (R:=1417710524) (t:=2) (j:=6) (k:=71) (r:=87) (len:=6697415)
      (by decide) (by decide) good6q2 good71q2 (by decide +kernel) (by intro i h;omega)
      (by decide) (by decide +kernel) (by decide)
    _ = _ := value2
end PrimeFourthUniversal.Cross.Split87
