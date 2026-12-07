import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 43, 241, 3, 7, 5, 3, 137, 18581212795706455, 3, 5, 7, 3, 419, 139, 3, 11, 17, 3, 23592264111883436, 5, 3, 13, 71, 3, 5, 31, 3, 107, 19659073336728151, 3, 37, 7, 3, 17, 5, 3, 18938772013808367, 11, 3, 5, 83, 3, 19, 23, 3, 7, 179, 3, 11, 5, 3, 14699364332574384, 7, 3, 5, 89, 3, 9290340001522264, 24050691014591524, 3, 13, 19, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 36178 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp36178 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 289425≤d) (hi : d<289937) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<36178+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
