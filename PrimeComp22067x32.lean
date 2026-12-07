import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [854739430024695, 5, 3, 7, 317, 3, 5, 137, 3, 5061898264031990, 7, 3, 173, 1400646348782239, 3, 13, 5, 3, 17, 109, 3, 5, 1355116780816920, 3, 7, 11, 3, 5390871748340311, 13, 3, 1008778551478572, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 22067 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp22067 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 176537≤d) (hi : d<176793) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<22067+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
