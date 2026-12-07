import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 13, 3, 23, 7, 3, 61, 101, 3, 19, 5, 3, 73, 11, 3, 5, 71, 3, 7, 41, 3, 421, 503, 3, 11, 5, 3, 13, 19, 3, 5, 5537471208017915, 3, 367, 20950451891829023, 3, 43, 379, 3, 7, 5, 3, 17, 83, 3, 5, 7, 3, 137, 23, 3, 6235829982075601, 13770616647799589, 3, 12321277528183065, 5, 3, 11, 14015140723790990, 3, 5, 33066275130556398, 3, 1330991597943536]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 40658 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp40658 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 325265≤d) (hi : d<325777) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<40658+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
