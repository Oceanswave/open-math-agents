import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [13, 3, 23, 17, 3, 14029046413746390, 5, 3, 22370042013350172, 373, 3, 5, 19, 3, 4008998564674473, 29, 3, 17807859057594359, 7, 3, 17, 5, 3, 1393535708330850, 11884820922095612, 3, 5, 18451160113165878, 3, 11, 28815921100103855, 3, 7, 241, 3, 23476563406411419, 5, 3, 31, 7, 3, 5, 359, 3, 29, 30663091435184432, 3, 4389698581163566, 23, 3, 19, 5, 3, 7, 17, 3, 5, 157, 3, 20904066982275332, 7, 3, 11, 24643635770960431]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 39762 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp39762 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 318097≤d) (hi : d<318609) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<39762+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
