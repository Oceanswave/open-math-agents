import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [293, 23, 3, 41, 5, 3, 7, 547, 3, 5, 11, 3, 47, 7, 3, 13, 2419089907266216, 3, 191, 5, 3, 11, 19085665157387515, 3, 5, 17, 3, 7, 13, 3, 861125911557232, 69791186146712, 3, 3558177101425764, 5, 3, 37, 61, 3, 5, 6677460061199571, 3, 17, 11, 3, 19291575141608377, 14006097663721002, 3, 7, 5, 3, 463, 1666070886289314, 3, 5, 7, 3, 53, 3534204674704554, 3, 97, 109, 3, 29]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 37394 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp37394 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 299153≤d) (hi : d<299665) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<37394+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
