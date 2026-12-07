import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [53, 3, 5, 113, 3, 7, 19, 3, 59, 11, 3, 137, 5, 3, 1810277615524709, 31, 3, 5, 17, 3, 11, 331, 3, 43, 249309591622601, 3, 7, 5, 3, 71, 13, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 22611 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp22611 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 180889≤d) (hi : d<181145) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<22611+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
