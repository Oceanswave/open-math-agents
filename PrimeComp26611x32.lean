import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 7421892108879952, 5, 3, 149, 71, 3, 5, 13, 3, 2420795408941340, 89, 3, 11, 31, 3, 7, 5, 3, 163, 23, 3, 5, 7, 3, 409, 3773641503259948, 3, 53, 29, 3, 131]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 26611 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp26611 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 212889≤d) (hi : d<213145) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<26611+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
