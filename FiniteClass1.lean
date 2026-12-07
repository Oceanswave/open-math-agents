import RepProjection
import Local6q1Correct
import Local71q1Correct
import LocalPop1
namespace PrimeFourthUniversal.Cross.Split87
open Net Net.Local Finset
open scoped Classical
set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem actual1 : ((range 6697415).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(1330644130+(13*i+1))+87))).card=6655156 := by
  calc
    _ = _ := Segment.class_count (M:=13) (L:=1330644130) (R:=1417710524) (t:=1) (j:=6) (k:=71) (r:=87) (len:=6697415)
      (by decide) (by decide) good6q1 good71q1 (by decide +kernel) (by intro i h;omega)
      (by decide) (by decide +kernel) (by decide)
    _ = _ := value1
end PrimeFourthUniversal.Cross.Split87
