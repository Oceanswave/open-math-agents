import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 7, 11, 3, 73, 8169717484359307, 3, 19, 5, 3, 2677478229231445, 13, 3, 5, 59, 3, 31, 149, 3, 109, 6879874390454907, 3, 7, 5, 3, 1020051941628669, 19, 3, 5, 7, 3, 79]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 25555 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp25555 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 204441≤d) (hi : d<204697) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<25555+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
