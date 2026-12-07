import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [17, 11, 3, 7, 19, 3, 3131188197971353, 5, 3, 1584594467498327, 7, 3, 5, 4504916272150790, 3, 3872667395963814, 124787195034304, 3, 6352050160242923, 2095537289049266, 3, 31, 5, 3, 7, 433, 3, 5, 1077299650539950, 3, 277, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 23411 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp23411 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 187289≤d) (hi : d<187545) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<23411+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
