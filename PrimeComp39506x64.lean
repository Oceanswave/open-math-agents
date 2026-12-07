import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [317, 7, 3, 15884478537950999, 17, 3, 23679269667905129, 5, 3, 13, 11, 3, 5, 12199771420634820, 3, 7, 17756673286814, 3, 27851464309269055, 30830263550318411, 3, 11, 5, 3, 31038895739827842, 229, 3, 5, 23, 3, 211, 22206373835726056, 3, 37, 19234874080052408, 3, 7, 5, 3, 29, 19, 3, 5, 7, 3, 397, 31, 3, 13, 67, 3, 23, 5, 3, 11, 17, 3, 5, 113, 3, 61, 13, 3, 79]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 39506 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp39506 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 316049≤d) (hi : d<316561) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<39506+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
