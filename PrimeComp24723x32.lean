import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 223, 19, 3, 5, 181, 3, 53, 11, 3, 13, 433, 3, 7, 5, 3, 5345348929344889, 43, 3, 5, 7, 3, 550789825222861, 13, 3, 127, 389, 3, 7749342779654650, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 24723 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp24723 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 197785≤d) (hi : d<198041) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<24723+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
