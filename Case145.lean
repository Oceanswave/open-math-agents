import Data145
import Combined
namespace R145
open PrimeFourthWindows PrimeFourthWide FullCountInput Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
theorem wanted : ready 64 231592048 231592050 145 base steps=true := by decide +kernel
theorem exact_count : 231592050-ones 231592050 (marked 231592050 steps base 145)=167580748 := by decide +kernel
open scoped Classical in
theorem low : ((range 231592050).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*q+145))).card=167580748 :=
  (counted_below 64 231592048 231592050 145 base (by decide) inputs same steps compatible_data safe_data wanted (by decide) (by decide)).trans exact_count
end R145
