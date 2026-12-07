import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 59, 331, 3, 5, 127, 3, 10276358484832406, 14394764472360946, 3, 17, 13, 3, 7, 5, 3, 23, 11, 3, 5, 7, 3, 671297791610848, 71, 3, 107, 20774817573299579, 3, 11, 5, 3, 10083641127580882, 383, 3, 5, 19474614084372281, 3, 13, 43, 3, 19728338968840998, 7, 3, 11306302756530371, 5, 3, 6804743036389383, 9372363320735635, 3, 5, 11, 3, 9310296285403769, 5233118693973351, 3, 7, 163, 3, 7390410428739093, 5, 3, 11, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 35538 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp35538 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 284305≤d) (hi : d<284817) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<35538+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
