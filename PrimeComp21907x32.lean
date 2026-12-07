import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 7, 3, 59, 307, 3, 19, 17, 3, 271, 5, 3, 5122498992879878, 157, 3, 5, 3695982766022678, 3, 13, 11, 3, 3547886044431801, 7, 3, 17, 5, 3, 2568355629149185, 113, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 21907 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp21907 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 175257≤d) (hi : d<175513) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<21907+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
