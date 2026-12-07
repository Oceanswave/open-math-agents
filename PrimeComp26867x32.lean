import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [59, 5, 3, 103, 227, 3, 5, 9576808154929008, 3, 211, 11, 3, 7, 359, 3, 109, 5, 3, 37, 7, 3, 5, 89, 3, 43, 13, 3, 7258228160191627, 7483900632614776, 3, 107, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 26867 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp26867 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 214937≤d) (hi : d<215193) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<26867+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
