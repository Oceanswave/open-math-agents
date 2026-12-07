import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [41, 7, 3, 89, 5, 3, 11, 13505442959367280, 3, 5, 3359840165307248, 3, 13, 59, 3, 7, 6928866857254052, 3, 893817718358391, 5, 3, 33480245875041124, 7, 3, 5, 13, 3, 53, 11, 3, 17962062675329909, 19, 3, 6316419080192397, 5, 3, 7, 131, 3, 5, 32795433805376788, 3, 71, 7, 3, 461, 37, 3, 29, 5, 3, 13, 27519994631600658, 3, 5, 31, 3, 7, 15272658929324055, 3, 37580058307802362, 11, 3, 311]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 42194 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp42194 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 337553≤d) (hi : d<338065) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<42194+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
