import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 17, 7, 3, 19, 5, 3, 223, 23544600393144894, 3, 5, 109, 3, 13, 2272590490981456, 3, 7, 73, 3, 24991728033236293, 5, 3, 12496793770589053, 7, 3, 5, 13, 3, 31, 25205888489851192, 3, 9864339798536308, 11, 3, 107, 5, 3, 7, 59, 3, 5, 14820654813796116, 3, 11, 7, 3, 197, 401, 3, 79, 5, 3, 13, 27410632277073729, 3, 5, 23, 3, 7, 31, 3, 19, 9641406174251761, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 38098 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp38098 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 304785≤d) (hi : d<305297) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<38098+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
