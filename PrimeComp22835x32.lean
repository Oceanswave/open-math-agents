import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3622006639812077, 13, 3, 5, 5731041904777000, 3, 29, 41, 3, 127, 19, 3, 7, 5, 3, 17, 11, 3, 5, 7, 3, 83, 473045233795871, 3, 23, 199, 3, 11, 5, 3, 453279785096107, 2277272332236703]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 22835 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp22835 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 182681≤d) (hi : d<182937) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<22835+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
