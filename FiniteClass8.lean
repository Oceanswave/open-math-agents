import RepProjection
import Local6q8Correct
import Local71q8Correct
import LocalPop8
namespace PrimeFourthUniversal.Cross.Split87
open Net Net.Local Finset
open scoped Classical
set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem actual8 : ((range 6697415).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(1330644130+(13*i+8))+87))).card=6613487 := by
  calc
    _ = _ := Segment.class_count (M:=13) (L:=1330644130) (R:=1417710524) (t:=8) (j:=6) (k:=71) (r:=87) (len:=6697415)
      (by decide) (by decide) good6q8 good71q8 (by decide +kernel) (by intro i h;omega)
      (by decide) (by decide +kernel) (by decide)
    _ = _ := value8
end PrimeFourthUniversal.Cross.Split87
