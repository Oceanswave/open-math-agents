import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 23, 3, 13, 151, 3, 19, 6550802631141299, 3, 7, 5, 3, 227, 41, 3, 5, 7, 3, 157, 11, 3, 1221256793528677, 239, 3, 23, 5, 3, 131, 3632113034361034, 3, 5, 29]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 25043 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp25043 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 200345≤d) (hi : d<200601) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<25043+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
