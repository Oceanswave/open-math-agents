import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 8159430052163785, 13, 3, 5, 329419081452851, 3, 7, 1665354821487035, 3, 17, 10057299495991081, 3, 23, 5, 3, 3753223800506913, 11, 3, 5, 37, 3, 1559065657645879, 41, 3, 43, 3597894633096741, 3, 7, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 27123 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp27123 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 216985≤d) (hi : d<217241) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<27123+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
