import TenMillionFarey
import FiveMillionSignedScan
open private MinkowskiSeparation.Bisection.locked_forced_ten from TenMillionFarey
open private MinkowskiSeparation.Bisection.extend_index from ForcedSignedScan
namespace MinkowskiSeparation.Bisection
open MinkowskiSeparation.Jump MinkowskiSeparation.CenterGrowth
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem through5500000 : through 5500000:=through_step through5000000 locked5000000 locked5500000 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Nested;decide +kernel)
theorem through6050000 : through 6050000:=through_step through5500000 locked5500000 locked6050000 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Nested;decide +kernel)
theorem through6655000 : through 6655000:=through_step through6050000 locked6050000 locked6655000 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Nested;decide +kernel)
theorem through7320500 : through 7320500:=through_step through6655000 locked6655000 locked7320500 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Nested;decide +kernel)
theorem through8052550 : through 8052550:=through_step through7320500 locked7320500 locked8052550 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Nested;decide +kernel)
theorem through8857805 : through 8857805:=through_step through8052550 locked8052550 locked8857805 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Nested;decide +kernel)
theorem through9743585 : through 9743585:=through_step through8857805 locked8857805 locked9743585 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Nested;decide +kernel)
theorem through10000000 : through 10000000:=through_step through9743585 locked9743585 locked10000000 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Nested;decide +kernel)
theorem through11432464:through 11432464:=MinkowskiSeparation.Bisection.extend_index (s:=cell10000000) (a:=10000000) (j:=forcedIndexTenMillion)
  through10000000 locked10000000 MinkowskiSeparation.Bisection.locked_forced_ten (by decide +kernel)
  (by decide +kernel) (by decide +kernel)
theorem scan_ten_million (n:ℕ) (early:16+n < 11432464):
    (possible (other (registers n)) ↔ n=0) ∧ extinct 1 (other (registers n))=true:=by
  by_cases z:n=0
  · subst n;exact ⟨⟨fun _=>rfl,fun _=>by decide +kernel⟩,by decide +kernel⟩
  · have stop:=no_other_of_single n (through11432464 (16+n+1) (by omega) (by omega))
    exact ⟨⟨fun h=>(stop h).elim,fun h=>(z h).elim⟩,by simp [stop]⟩
#print axioms scan_ten_million
end MinkowskiSeparation.Bisection
