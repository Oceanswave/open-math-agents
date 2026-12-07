import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [1297225260522881, 3, 5, 173, 3, 11, 25165306760813443, 3, 13, 25441643390533321, 3, 7, 5, 3, 30509671504134224, 23, 3, 5, 7, 3, 184020544742771, 13, 3, 89, 37, 3, 127, 5, 3, 30069107150913561, 26409577015003472, 3, 5, 397, 3, 283, 17, 3, 11, 7, 3, 18959881413377267, 5, 3, 27213861730132843, 2663340523126977, 3, 5, 27578986469221167, 3, 337, 10142394129439845, 3, 7, 35037636285778358, 3, 1191422084638252, 5, 3, 1303811405537542, 7, 3, 5, 29]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 41106 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp41106 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 328849≤d) (hi : d<329361) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<41106+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
