import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 3, 3353543996878569, 79, 3, 41, 13308358908937680, 3, 8814504794037684, 5, 3, 7102816468871010, 17, 3, 5, 29, 3, 13, 6413174953346843, 3, 11, 7, 3, 331, 5, 3, 31, 23, 3, 5, 13, 3, 19, 83, 3, 7, 251, 3, 18594090391942962, 5, 3, 2425706334973458, 7, 3, 5, 18119216462019022, 3, 7190819511091627, 59, 3, 23, 19, 3, 11, 5, 3, 7, 31, 3, 5, 19711114427301082, 3, 179, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 34194 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp34194 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 273553≤d) (hi : d<274065) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<34194+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
