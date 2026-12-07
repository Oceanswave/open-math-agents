import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 7, 43, 3, 5, 3840934242568776, 3, 2823997102133237, 7, 3, 229, 37, 3, 394054155841112, 5, 3, 1701254692162251, 79, 3, 5, 2452288193528698, 3, 7, 2087794121831363, 3, 11, 3698121169944832, 3, 2853305144507391, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 22803 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp22803 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 182425≤d) (hi : d<182681) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<22803+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
