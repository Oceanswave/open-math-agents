import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [23, 11, 3, 113, 14119324166813031, 3, 24468298630335060, 5, 3, 3872772603307607, 19, 3, 5, 41, 3, 13, 127, 3, 31, 7, 3, 20703029127503317, 5, 3, 491, 27635233754830603, 3, 5, 13, 3, 29, 17, 3, 7, 11, 3, 73, 5, 3, 37, 7, 3, 5, 744424793174193, 3, 11, 23, 3, 17, 31, 3, 257, 5, 3, 7, 163, 3, 5, 83, 3, 241, 7, 3, 71]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 42386 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp42386 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 339089≤d) (hi : d<339601) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<42386+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
