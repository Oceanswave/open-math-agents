import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 4177665842441093, 3, 23, 2531355739206160, 3, 139, 293, 3, 4105352383677462, 5, 3, 7, 3188782976737095, 3, 5, 61, 3, 191, 7, 3, 11, 41, 3, 13, 5, 3, 67, 2422915886486611, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 24787 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp24787 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 198297≤d) (hi : d<198553) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<24787+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
