import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 5088906242103043, 7, 3, 5, 13, 3, 11, 7247952128303054, 3, 6493766676555772, 536147180141959, 3, 3637744911180655, 5, 3, 7, 373, 3, 5, 347, 3, 23, 7, 3, 7489888162649455, 331, 3, 7703648460406346, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 28563 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp28563 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 228505≤d) (hi : d<228761) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<28563+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
