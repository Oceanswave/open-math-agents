import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 58717243504583795, 7, 3, 5, 37, 3, 13, 38671261667193603, 3, 163, 49095469478719151, 3, 11, 5, 3, 7, 44978112429507380, 3, 5, 13, 3, 433, 7, 3, 499, 409, 3, 311, 5, 3, 103, 389, 3, 5, 11, 3, 7, 17, 3, 19362352298113726, 47, 3, 53, 5, 3, 11, 33574492762304030, 3, 5, 23, 3, 19, 283, 3, 17, 67, 3, 7, 5, 3, 73, 139, 3, 5, 7, 3, 40747457889193529, 11, 3, 37869416830677697, 19, 3, 23, 5, 3, 24310405072119762, 49600886947497423, 3, 5, 68166904460815752, 3, 36536921021848906, 31, 3, 13, 7, 3, 47, 5, 3, 6865861899020277, 359, 3, 5, 55112178079536895, 3, 79, 13, 3, 7, 11, 3, 173, 5, 3, 17, 7, 3, 5, 10760513331125470, 3, 11, 479, 3, 101, 37, 3, 52898314890617855, 5, 3, 7, 643, 3, 5, 313, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 51558 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp51558 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 412465≤d) (hi : d<413489) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<51558+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
