import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [11, 23, 3, 47, 37, 3, 7, 5, 3, 5950174778073474, 467, 3, 5, 7, 3, 331, 7263370146222164, 3, 13, 17, 3, 19, 5, 3, 23, 31, 3, 5, 6303832143300966, 3, 9565906958396205, 13]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 27251 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp27251 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 218009≤d) (hi : d<218265) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<27251+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
