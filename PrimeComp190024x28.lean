import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 167, 19, 3, 5, 11, 3, 197, 439, 3, 1229, 7, 3, 67, 5, 3, 11, 2852093164535216465, 3, 5, 101, 3, 23, 293, 3, 7, 1412717714890379034, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod4096 190024 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp190024 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 1520193≤d) (hi : d<1520417) : ExcludesThrough 4096 d := by
  apply from_band sf4096 (fun _ => holds4096) run pr mod (by omega)
  change d/8<190024+28
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
