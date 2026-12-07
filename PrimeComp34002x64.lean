import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [17, 3, 199, 7, 3, 197, 5, 3, 157, 241, 3, 5, 23, 3, 11, 19, 3, 7, 127, 3, 47, 5, 3, 232723994885315, 7, 3, 5, 13, 3, 2653120743093240, 1808509293694314, 3, 31, 29, 3, 23, 5, 3, 7, 3134538911026369, 3, 5, 14727267468276587, 3, 6645375621992307, 7, 3, 11, 211, 3, 15855839679654635, 5, 3, 13, 2829881459912979, 3, 5, 53, 3, 7, 269, 3, 29, 31]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 34002 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp34002 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 272017≤d) (hi : d<272529) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<34002+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
