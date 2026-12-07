import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 7, 3, 11, 271, 3, 13, 151, 3, 101, 5, 3, 2520616353969870, 15569673352036043, 3, 5, 20214499813674355, 3, 157, 13, 3, 191, 7, 3, 47, 5, 3, 7378536338825643, 281, 3, 5, 14626217203134382, 3, 25491630318152309, 113, 3, 7, 31, 3, 89, 5, 3, 131, 7, 3, 5, 41, 3, 23, 19, 3, 3822975920003513, 137, 3, 97, 5, 3, 7, 11, 3, 5, 10001150087490990, 3, 18973996339190844]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 36818 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp36818 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 294545≤d) (hi : d<295057) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<36818+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
