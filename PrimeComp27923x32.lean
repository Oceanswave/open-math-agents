import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 127, 3, 41, 31, 3, 7, 2722821582950895, 3, 13, 5, 3, 9485679275818941, 7, 3, 5, 101, 3, 1343074244804642, 23, 3, 11, 13, 3, 7322642597530751, 5, 3, 7, 311, 3, 5, 8109493935009324]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 27923 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp27923 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 223385≤d) (hi : d<223641) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<27923+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
