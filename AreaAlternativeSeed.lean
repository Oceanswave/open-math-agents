import AreaAlternative
import CanonicalAreaMilestones
open private MinkowskiSeparation.Bisection.initial_sound from CanonicalAreaMilestones
namespace MinkowskiSeparation.Bisection
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem area_initial : OMA.R_oeis_a048820_R1_H3_R14.H2:=by
  change ∀ n:ℕ,n < 4096 → 6*(2:ℤ)^(16+n) < denProduct n
  intro n h
  exact MinkowskiSeparation.Bisection.initial_sound 4096 0 (by decide +kernel) n (by omega) h

end MinkowskiSeparation.Bisection
#print axioms MinkowskiSeparation.Bisection.area_initial
