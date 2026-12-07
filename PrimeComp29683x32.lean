import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 17, 19, 3, 13, 5, 3, 23, 173, 3, 5, 31, 3, 353, 37, 3, 59, 7, 3, 127, 5, 3, 167, 67, 3, 5, 4343366014960398, 3, 1407806922368829, 251, 3, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 29683 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp29683 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 237465≤d) (hi : d<237721) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<29683+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
