import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 32786104342104206, 14858262624082997, 3, 5, 11, 3, 25678924320299744, 41, 3, 7, 6168351125310273, 3, 83, 5, 3, 11, 7, 3, 5, 227, 3, 17, 16237299409837896, 3, 53, 23657834330230119, 3, 30464803992640326, 5, 3, 7, 13780064815324934, 3, 5, 8303864310126049, 3, 37043889654063469, 7, 3, 277, 61, 3, 13, 5, 3, 11762372154445916, 29, 3, 5, 167, 3, 7, 19, 3, 191, 13, 3, 12557846850728586, 5, 3, 15117197416592150, 47, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 42514 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp42514 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 340113≤d) (hi : d<340625) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<42514+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
