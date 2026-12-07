import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 31, 5, 3, 97, 1521864498145224, 3, 5, 2028209915490988, 3, 7, 11, 3, 13, 89, 3, 10967044809347646, 5, 3, 71, 37, 3, 5, 359, 3, 67, 13, 3, 19, 47, 3, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 29011 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp29011 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 232089≤d) (hi : d<232345) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<29011+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
