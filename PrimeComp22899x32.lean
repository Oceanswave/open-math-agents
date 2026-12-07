import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [29, 3, 13, 19, 3, 97, 23, 3, 401, 5, 3, 7, 2143684116964151, 3, 5, 13, 3, 5689792838551419, 7, 3, 181, 3712223662768447, 3, 303332933738292, 5, 3, 241, 37, 3, 5, 53, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 22899 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp22899 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 183193≤d) (hi : d<183449) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<22899+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
