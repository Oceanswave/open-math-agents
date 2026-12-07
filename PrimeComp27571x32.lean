import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 7, 5, 3, 59, 17, 3, 5, 7, 3, 11, 263, 3, 3497725018387212, 1729418824868905, 3, 83, 5, 3, 6514371755828966, 103, 3, 5, 13, 3, 277, 23, 3, 3377604004956507, 7, 3, 439]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 27571 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp27571 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 220569≤d) (hi : d<220825) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<27571+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
