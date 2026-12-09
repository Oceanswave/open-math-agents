import GapJump32000000
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem locked_area_strict:(2:ℕ)^36586458<cell32000000.b*cell32000000.d:=by
  have B:(2:ℕ)^18293229<cell32000000.b:=by decide +kernel
  have D:(2:ℕ)^18293229<cell32000000.d:=by decide +kernel
  rw [show 36586458=18293229+18293229 by decide,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt B D

#print axioms locked_area_strict
end MinkowskiSeparation.CenterGrowth
