import Data148
import Combined
namespace R148
open PrimeFourthWindows PrimeFourthWide FullCountInput Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
theorem wanted : ready 67 315004934 315005126 148 base steps=true := by decide +kernel
theorem exact_count : 315005126-ones 315005126 (marked 315005126 steps base 148)=227298024 := by decide +kernel
open scoped Classical in
theorem low : ((range 315005126).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*q+148))).card=227298024 :=
  (counted_below 67 315004934 315005126 148 base (by decide) inputs same steps compatible_data safe_data wanted (by decide) (by decide)).trans exact_count
end R148
