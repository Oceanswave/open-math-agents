import Data151
import Leaner
namespace R151
open PrimeFourthWindows PrimeFourthWide FullCountInput Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
theorem wanted : ready 70 430985172 430987421 151 base steps=true := by decide +kernel
theorem exact_count : 430987421-ones 430987421 (marked 430987421 steps base 151)=93082930 := by
  rw [←fastMarked_eq]
  decide +kernel
open scoped Classical in
theorem low : ((range 430987421).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*q+151))).card=93082930 :=
  (counted_below 70 430985172 430987421 151 base (by decide) inputs same steps compatible_data safe_data wanted (by decide) (by decide)).trans exact_count
end R151
