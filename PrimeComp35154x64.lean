import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [13422602075583517, 3, 17150860431162616, 19, 3, 5883591191773019, 7, 3, 5327004828574547, 5, 3, 18575183536985501, 29, 3, 5, 3153107769113587, 3, 11, 53, 3, 7, 17, 3, 347, 5, 3, 229, 7, 3, 5, 397, 3, 13, 23, 3, 197, 43, 3, 17, 5, 3, 7, 271, 3, 5, 13, 3, 742944437648920, 7, 3, 11, 6312208107403234, 3, 71, 5, 3, 23, 101, 3, 5, 19, 3, 7, 16435062306336579]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 35154 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp35154 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 281233≤d) (hi : d<281745) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<35154+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
