import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 7, 1539856645144638, 3, 2225921551368809, 5, 3, 19, 7, 3, 5, 137, 3, 6233358377015237, 13, 3, 41, 11, 3, 379, 5, 3, 7, 37, 3, 5, 19, 3, 11, 7, 3, 127, 17, 3, 1522730623264176, 5, 3, 11733707538201139, 7807770133356385, 3, 5, 7073673580626801, 3, 7, 29, 3, 449, 509, 3, 17, 5, 3, 4217176116084378, 13, 3, 5, 337, 3, 3785773585440580, 10429727939023619, 3, 11, 4280307302557464, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 32338 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp32338 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 258705≤d) (hi : d<259217) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<32338+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
