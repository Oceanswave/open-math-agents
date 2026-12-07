import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [13, 17, 3, 5, 3230140601499748, 3, 7, 19, 3, 11, 7552977747469197, 3, 131, 5, 3, 2293635558021263, 43, 3, 5, 4828478412187426, 3, 1137488006132457, 47, 3, 8158693027735456, 1205173317153564, 3, 7, 5, 3, 73, 11]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 28595 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp28595 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 228761≤d) (hi : d<229017) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<28595+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
