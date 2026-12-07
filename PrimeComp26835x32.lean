import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [19, 3, 7, 5, 3, 13, 243785578338823, 3, 5, 7, 3, 293, 397, 3, 347, 79, 3, 7891683272394638, 5, 3, 11, 3360329034055744, 3, 5, 151, 3, 23, 17, 3, 9398835817021183, 7, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 26835 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp26835 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 214681≤d) (hi : d<214937) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<26835+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
