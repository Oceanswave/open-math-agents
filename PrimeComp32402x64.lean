import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 5, 3, 397, 131, 3, 5, 7, 3, 29, 199, 3, 257, 16609755656730750, 3, 13, 5, 3, 419, 11, 3, 5, 47, 3, 149, 23, 3, 61, 7, 3, 11, 5, 3, 37, 41, 3, 5, 139, 3, 109, 16584197530212108, 3, 7, 113, 3, 11012756817691017, 5, 3, 23, 7, 3, 5, 11, 3, 13, 14623880840920853, 3, 19, 16107744271413717, 3, 16236154387267520, 5, 3, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 32402 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp32402 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 259217≤d) (hi : d<259729) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<32402+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
