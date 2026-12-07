import RepProjection
import Local6q12Correct
import Local71q12Correct
import LocalPop12
namespace PrimeFourthUniversal.Cross.Split87
open Net Net.Local Finset
open scoped Classical
set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem actual12 : ((range 6697414).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(1330644130+(13*i+12))+87))).card=6663529 := by
  calc
    _ = _ := Segment.class_count (M:=13) (L:=1330644130) (R:=1417710524) (t:=12) (j:=6) (k:=71) (r:=87) (len:=6697414)
      (by decide) (by decide) good6q12 good71q12 (by decide +kernel) (by intro i h;omega)
      (by decide) (by decide +kernel) (by decide)
    _ = _ := value12
end PrimeFourthUniversal.Cross.Split87
