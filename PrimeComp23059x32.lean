import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 11, 1016968947223989, 3, 5, 7, 3, 23, 109, 3, 200907195219940, 13, 3, 5239372814827893, 5, 3, 367, 3582628429206024, 3, 5, 3684504107925372, 3, 1400131617560392, 11, 3, 151, 7, 3, 191, 5, 3, 938327862807037]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 23059 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp23059 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 184473≤d) (hi : d<184729) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<23059+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
