import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 4773114932507031, 53, 3, 5, 73, 3, 13, 5932032829664886, 3, 17, 7, 3, 419, 5, 3, 47, 9918927574793082, 3, 5, 13, 3, 223, 4072053415330106, 3, 7, 11, 3, 43, 5, 3, 8929380078884009]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 27379 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp27379 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 219033≤d) (hi : d<219289) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<27379+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
