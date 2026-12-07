import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [139, 19, 3, 5, 101, 3, 7, 31, 3, 29, 4291688698553823, 3, 13, 5, 3, 37, 5146665461821979, 3, 5, 11, 3, 47, 283, 3, 41, 13, 3, 7, 5, 3, 11, 173]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 21875 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp21875 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 175001≤d) (hi : d<175257) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<21875+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
