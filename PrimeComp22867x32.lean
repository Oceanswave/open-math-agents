import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 4764698378512164, 3, 5184197301724176, 67, 3, 31, 7, 3, 397, 5, 3, 3162147133531646, 163, 3, 5, 11, 3, 2355118115064400, 277, 3, 7, 149, 3, 43, 5, 3, 11, 7, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 22867 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp22867 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 182937≤d) (hi : d<183193) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<22867+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
