import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 17, 1441833743942952, 3, 5, 7, 3, 11, 53, 3, 355724547884192, 850412807471935, 3, 1753188237379780, 5, 3, 73, 19, 3, 5, 31, 3, 37, 199, 3, 89, 7, 3, 23, 5, 3, 13]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 26419 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp26419 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 211353≤d) (hi : d<211609) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<26419+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
