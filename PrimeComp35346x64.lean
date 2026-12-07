import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [6087350034759932, 3, 5, 7, 3, 19512298038813379, 277, 3, 7215924718588557, 13, 3, 61, 5, 3, 22577393003526693, 21152069037249636, 3, 5, 9993774604801784, 3, 19, 31, 3, 11, 7, 3, 9522114464138642, 5, 3, 38014149005466, 22536575570565622, 3, 5, 17, 3, 13, 79, 3, 7, 19, 3, 11386718730257467, 5, 3, 15003714140202087, 7, 3, 5, 13, 3, 17, 199, 3, 16561356393146134, 173, 3, 11, 5, 3, 7, 149, 3, 5, 229]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 35346 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp35346 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 282769≤d) (hi : d<283281) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<35346+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
