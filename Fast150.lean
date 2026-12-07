import Data150
import Leaner
namespace R150
open PrimeFourthWindows PrimeFourthWide FullCountInput Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
theorem wanted : ready 69 390994984 390996067 150 base steps=true := by decide +kernel
theorem exact_count : 390996067-ones 390996067 (marked 390996067 steps base 150)=247855669 := by
  rw [←fastMarked_eq]
  decide +kernel
open scoped Classical in
theorem low : ((range 390996067).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*q+150))).card=247855669 :=
  (counted_below 69 390994984 390996067 150 base (by decide) inputs same steps compatible_data safe_data wanted (by decide) (by decide)).trans exact_count
end R150
