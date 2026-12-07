import RepProjection
import Local6q10Correct
import Local71q10Correct
import LocalPop10
namespace PrimeFourthUniversal.Cross.Split87
open Net Net.Local Finset
open scoped Classical
set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem actual10 : ((range 6697415).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(1330644130+(13*i+10))+87))).card=6629343 := by
  calc
    _ = _ := Segment.class_count (M:=13) (L:=1330644130) (R:=1417710524) (t:=10) (j:=6) (k:=71) (r:=87) (len:=6697415)
      (by decide) (by decide) good6q10 good71q10 (by decide +kernel) (by intro i h;omega)
      (by decide) (by decide +kernel) (by decide)
    _ = _ := value10
end PrimeFourthUniversal.Cross.Split87
