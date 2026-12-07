import Data149
import Leaner
namespace R149
open PrimeFourthWindows PrimeFourthWide FullCountInput Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
theorem wanted : ready 68 352016561 352017101 149 base steps=true := by decide +kernel
theorem exact_count : 352017101-ones 352017101 (marked 352017101 steps base 149)=249169768 := by
  rw [←fastMarked_eq]
  decide +kernel
open scoped Classical in
theorem low : ((range 352017101).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*q+149))).card=249169768 :=
  (counted_below 68 352016561 352017101 149 base (by decide) inputs same steps compatible_data safe_data wanted (by decide) (by decide)).trans exact_count
end R149
