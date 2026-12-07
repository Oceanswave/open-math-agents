import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 4923563909764145, 43, 3, 7, 13, 3, 4085860166880220, 5, 3, 347, 7, 3, 5, 73044075826127, 3, 167, 3626947004992942, 3, 4410007319700174, 47, 3, 11, 5, 3, 7, 3129617799052825, 3, 5, 37, 3, 13]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 22675 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp22675 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 181401≤d) (hi : d<181657) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<22675+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
