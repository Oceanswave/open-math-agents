import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [2409928429048232, 2142288326914658, 3, 11, 5, 3, 41, 6354054648927959, 3, 5, 97, 3, 12723897613955747, 6857060249093323, 3, 4567107527616707, 43, 3, 7, 5, 3, 584099130170537, 311, 3, 5, 7, 3, 11960180251404863, 499, 3, 359, 13, 3, 14270732556220128, 5, 3, 11, 281, 3, 5, 23, 3, 5667086834685506, 191, 3, 31, 7, 3, 17, 5, 3, 179, 3686016107961106, 3, 5, 19, 3, 13, 11, 3, 7, 7812426880267726, 3, 23]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 32594 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp32594 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 260753≤d) (hi : d<261265) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<32594+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
