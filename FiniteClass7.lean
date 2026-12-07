import RepProjection
import Local6q7Correct
import Local71q7Correct
import LocalPop7
namespace PrimeFourthUniversal.Cross.Split87
open Net Net.Local Finset
open scoped Classical
set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem actual7 : ((range 6697415).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(1330644130+(13*i+7))+87))).card=6648610 := by
  calc
    _ = _ := Segment.class_count (M:=13) (L:=1330644130) (R:=1417710524) (t:=7) (j:=6) (k:=71) (r:=87) (len:=6697415)
      (by decide) (by decide) good6q7 good71q7 (by decide +kernel) (by intro i h;omega)
      (by decide) (by decide +kernel) (by decide)
    _ = _ := value7
end PrimeFourthUniversal.Cross.Split87
