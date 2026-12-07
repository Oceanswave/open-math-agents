import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 29, 7, 3, 5, 79, 3, 101, 11, 3, 13, 127, 3, 149, 5, 3, 7, 41, 3, 5, 4768232282432522, 3, 47, 7, 3, 67, 193, 3, 83, 5, 3, 277]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 22579 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp22579 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 180633≤d) (hi : d<180889) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<22579+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
