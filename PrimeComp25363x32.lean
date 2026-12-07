import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 29, 217284689865842, 3, 7, 5, 3, 11, 13, 3, 5, 7, 3, 89, 5210793836403089, 3, 191, 277, 3, 4259587387821789, 5, 3, 31, 43, 3, 5, 23, 3, 19, 11, 3, 223]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 25363 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp25363 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 202905≤d) (hi : d<203161) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<25363+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
