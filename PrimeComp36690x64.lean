import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [37, 3, 109, 5, 3, 43, 19, 3, 5, 61, 3, 47, 6103188956861582, 3, 3807496413815218, 17, 3, 7, 5, 3, 10356046196748965, 11, 3, 5, 7, 3, 22597665315562638, 83, 3, 167, 13, 3, 11, 5, 3, 79, 101, 3, 5, 131, 3, 31, 29, 3, 19, 7, 3, 277, 5, 3, 251, 41, 3, 5, 11, 3, 13, 149, 3, 7, 15094754701538232, 3, 269, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 36690 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp36690 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 293521≤d) (hi : d<294033) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<36690+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
