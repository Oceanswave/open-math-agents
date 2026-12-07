import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [524841118934701, 3, 5, 29, 3, 17, 2755391504568694, 3, 4479480470899576, 223, 3, 7, 5, 3, 7633303644979253, 3383265553215234, 3, 5, 7, 3, 13, 19, 3, 31, 7907040023538873, 3, 409, 5, 3, 11, 107, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 30291 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp30291 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 242329≤d) (hi : d<242585) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<30291+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
