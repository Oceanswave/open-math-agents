import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [37, 3, 167, 11, 3, 251, 7, 3, 10344775249278083, 5, 3, 31, 13, 3, 5, 2202457794204151, 3, 226002781016305, 2364091847994012, 3, 7, 211, 3, 463, 5, 3, 293, 7, 3, 5, 17, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 27699 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp27699 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 221593≤d) (hi : d<221849) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<27699+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
