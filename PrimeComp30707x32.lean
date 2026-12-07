import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [167, 5, 3, 271177001383371, 19, 3, 5, 13, 3, 11, 31, 3, 7142455705440236, 53, 3, 7, 5, 3, 23, 409, 3, 5, 7, 3, 8040685601419136, 47, 3, 71, 14758322558142368, 3, 1983342713456915, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 30707 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp30707 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 245657≤d) (hi : d<245913) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<30707+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
