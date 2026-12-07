import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [4256845916964884, 3, 7, 11, 3, 31, 5, 3, 12153800805898156, 7, 3, 5, 53, 3, 11, 19, 3, 2379480786866726, 211, 3, 103, 5, 3, 7, 17, 3, 5, 89, 3, 13, 7, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 30867 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp30867 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 246937≤d) (hi : d<247193) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<30867+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
