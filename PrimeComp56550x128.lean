import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [9215309444957786, 3, 7, 5, 3, 11, 373, 3, 5, 7, 3, 17, 67571513945914844, 3, 149, 23975217752203671, 3, 27654580354660107, 5, 3, 19, 13, 3, 5, 499, 3, 439, 11, 3, 70541488487535178, 7, 3, 47, 5, 3, 41, 23848633360552560, 3, 5, 19, 3, 401, 167, 3, 7, 17, 3, 13, 5, 3, 23, 7, 3, 5, 43, 3, 151, 21637752082221306, 3, 82520010631380744, 11, 3, 17, 5, 3, 7, 673, 3, 5, 72864950179690402, 3, 11, 7, 3, 317, 139, 3, 19, 5, 3, 449, 179, 3, 5, 24521184512265062, 3, 7, 53, 3, 109, 67, 3, 85469237211548251, 5, 3, 29819638023180124, 17, 3, 5, 13, 3, 69028446387619985, 51502920248840015, 3, 11, 29, 3, 7, 5, 3, 97, 67296642342584440, 3, 5, 7, 3, 58423475223944043, 41, 3, 23, 37, 3, 34395327193053403, 5, 3, 13, 11, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 56550 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp56550 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 452401≤d) (hi : d<453425) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<56550+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
