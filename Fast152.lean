import Data152
import Leaner
namespace R152
open PrimeFourthWindows PrimeFourthWide FullCountInput Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
theorem wanted : ready 71 395072441 395077637 152 base steps=true := by decide +kernel
theorem exact_count : 395077637-ones 395077637 (marked 395077637 steps base 152)=3034126 := by
  rw [←fastMarked_eq]
  decide +kernel
open scoped Classical in
theorem low : ((range 395077637).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*q+152))).card=3034126 :=
  (counted_below 71 395072441 395077637 152 base (by decide) inputs same steps compatible_data safe_data wanted (by decide) (by decide)).trans exact_count
end R152
