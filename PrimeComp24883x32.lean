import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 7, 962022257612410, 3, 37, 5, 3, 13, 7, 3, 5, 1491612087959583, 3, 151, 11, 3, 2248251580424454, 29, 3, 73, 5, 3, 7, 23, 3, 5, 101, 3, 7554416556351284, 7, 3, 1153709154514826]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 24883 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp24883 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 199065≤d) (hi : d<199321) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<24883+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
