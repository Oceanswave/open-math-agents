import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 23850163480863012, 3, 151, 47, 3, 367, 17, 3, 7, 5, 3, 547, 16324021660249036, 3, 5, 7, 3, 13, 21987173131199722, 3, 11, 26464517421659288, 3, 17, 5, 3, 2615160420702644, 53, 3, 5, 13, 3, 23832974266524346, 16354769102512187, 3, 9193166026861882, 7, 3, 23, 5, 3, 311, 11, 3, 5, 31, 3, 11107306775456575, 281, 3, 7, 149, 3, 11, 5, 3, 13, 7, 3, 5, 43, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 38482 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp38482 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 307857≤d) (hi : d<308369) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<38482+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
