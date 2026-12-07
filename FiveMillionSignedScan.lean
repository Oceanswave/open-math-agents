import FiveMillionFarey
import ForcedSignedScan
open private MinkowskiSeparation.Bisection.locked_forced_five from FiveMillionFarey
open private MinkowskiSeparation.Bisection.extend_index from ForcedSignedScan
namespace MinkowskiSeparation.Bisection
open MinkowskiSeparation.Jump MinkowskiSeparation.CenterGrowth
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem through3300000 : through 3300000:=through_step through3000000 locked3000000 locked3300000 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Nested;decide +kernel)
theorem through3630000 : through 3630000:=through_step through3300000 locked3300000 locked3630000 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Nested;decide +kernel)
theorem through3993000 : through 3993000:=through_step through3630000 locked3630000 locked3993000 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Nested;decide +kernel)
theorem through4392300 : through 4392300:=through_step through3993000 locked3993000 locked4392300 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Nested;decide +kernel)
theorem through4831530 : through 4831530:=through_step through4392300 locked4392300 locked4831530 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Nested;decide +kernel)
theorem through5000000 : through 5000000:=through_step through4831530 locked4831530 locked5000000 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Nested;decide +kernel)
theorem through5715784:through 5715784:=MinkowskiSeparation.Bisection.extend_index (s:=cell5000000) (a:=5000000) (j:=forcedIndexFiveMillion)
  through5000000 locked5000000 MinkowskiSeparation.Bisection.locked_forced_five (by decide +kernel)
  (by decide +kernel) (by decide +kernel)
theorem scan_five_million (n:ℕ) (early:16+n < 5715784):
    (possible (other (registers n)) ↔ n=0) ∧ extinct 1 (other (registers n))=true:=by
  by_cases z:n=0
  · subst n;exact ⟨⟨fun _=>rfl,fun _=>by decide +kernel⟩,by decide +kernel⟩
  · have stop:=no_other_of_single n (through5715784 (16+n+1) (by omega) (by omega))
    exact ⟨⟨fun h=>(stop h).elim,fun h=>(z h).elim⟩,by simp [stop]⟩
#print axioms scan_five_million
end MinkowskiSeparation.Bisection
