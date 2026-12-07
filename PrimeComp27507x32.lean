import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [10046478830414658, 3, 7, 29, 3, 89, 5, 3, 11, 7, 3, 5, 19, 3, 447489807930528, 10191048093572521, 3, 31, 17, 3, 9153101221878513, 5, 3, 7, 257, 3, 5, 167, 3, 43, 7, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 27507 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp27507 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 220057≤d) (hi : d<220313) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<27507+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
