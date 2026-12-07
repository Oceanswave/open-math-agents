import Data146
import Combined
namespace R146
open PrimeFourthWindows PrimeFourthWide FullCountInput Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
theorem wanted : ready 65 257570536 257570548 146 base steps=true := by decide +kernel
theorem exact_count : 257570548-ones 257570548 (marked 257570548 steps base 146)=185810429 := by decide +kernel
open scoped Classical in
theorem low : ((range 257570548).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*q+146))).card=185810429 :=
  (counted_below 65 257570536 257570548 146 base (by decide) inputs same steps compatible_data safe_data wanted (by decide) (by decide)).trans exact_count
end R146
