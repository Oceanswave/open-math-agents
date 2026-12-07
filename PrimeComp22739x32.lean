import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [4058703595912711, 109, 3, 7, 5, 3, 13, 283, 3, 5, 7, 3, 1458926634242258, 11, 3, 29, 4315997130306592, 3, 4793599401304051, 5, 3, 41, 1328951409166381, 3, 5, 269, 3, 1094298318819167, 23, 3, 19, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 22739 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp22739 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 181913≤d) (hi : d<182169) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<22739+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
