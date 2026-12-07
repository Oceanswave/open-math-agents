import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 3, 1313394625106220, 10316947095210098, 3, 11, 5, 3, 421, 21309990506822808, 3, 5, 18337257849206057, 3, 7, 59, 3, 163, 17128541545124995, 3, 13, 5, 3, 19, 29, 3, 5, 11, 3, 71, 23, 3, 21153038591376977, 13, 3, 7, 5, 3, 11, 53, 3, 5, 7, 3, 17, 11111764267220483, 3, 5455817185758817, 4391132876797696, 3, 359, 5, 3, 23, 47, 3, 5, 12695734598917664, 3, 13, 11, 3, 13224259256508463, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 36882 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp36882 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 295057≤d) (hi : d<295569) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<36882+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
