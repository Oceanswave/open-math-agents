import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 53, 67, 3, 5, 7, 3, 1571319988340504, 1718259192284960, 3, 4977564699110239, 19, 3, 167, 5, 3, 11, 37, 3, 5, 4290166784779875, 3, 17, 4666240057120270, 3, 13, 7, 3, 29, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 25683 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp25683 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 205465≤d) (hi : d<205721) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<25683+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
