import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [13, 1131559999514824, 3, 7645252658651667, 1065287351492454, 3, 47, 5, 3, 23, 59, 3, 5, 11, 3, 290215001350141, 1395103685556650, 3, 2964548529269348, 7, 3, 520548081394435, 5, 3, 11, 127, 3, 5, 6539033270374918, 3, 7438840396811713, 67]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 24851 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp24851 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 198809≤d) (hi : d<199065) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<24851+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
