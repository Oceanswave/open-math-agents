import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [2370844228217012, 3, 5, 7, 3, 23, 67, 3, 17, 11, 3, 253044013435562, 5, 3, 9812224563594915, 13, 3, 5, 3238173693722295, 3, 11, 47, 3, 831070386587891, 7, 3, 10460198677240325, 5, 3, 1195366439438089, 37, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 27891 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp27891 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 223129≤d) (hi : d<223385) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<27891+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
