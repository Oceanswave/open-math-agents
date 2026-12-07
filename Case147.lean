import Data147
import Combined
namespace R147
open PrimeFourthWindows PrimeFourthWide FullCountInput Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
theorem wanted : ready 66 284296508 284296581 147 base steps=true := by decide +kernel
theorem exact_count : 284296581-ones 284296581 (marked 284296581 steps base 147)=205687352 := by decide +kernel
open scoped Classical in
theorem low : ((range 284296581).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*q+147))).card=205687352 :=
  (counted_below 66 284296508 284296581 147 base (by decide) inputs same steps compatible_data safe_data wanted (by decide) (by decide)).trans exact_count
end R147
