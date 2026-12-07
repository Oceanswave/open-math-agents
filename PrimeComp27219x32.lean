import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [17, 3, 59, 7, 3, 3066740429957767, 353, 3, 67, 5, 3, 13, 1790659831899041, 3, 5, 19, 3, 7, 193, 3, 359, 11, 3, 243130433372982, 5, 3, 31, 4264583482372865, 3, 5, 29, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 27219 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp27219 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 217753≤d) (hi : d<218009) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<27219+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
