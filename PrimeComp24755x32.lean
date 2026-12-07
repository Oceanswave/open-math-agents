import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [29, 73, 3, 5, 4978347351884548, 3, 113, 1970835248280662, 3, 19, 7, 3, 347, 5, 3, 71, 17, 3, 5, 112832896112267, 3, 11, 379, 3, 7, 2725108346142656, 3, 4682615052830500, 5, 3, 2500880412483647, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 24755 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp24755 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 198041≤d) (hi : d<198297) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<24755+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
