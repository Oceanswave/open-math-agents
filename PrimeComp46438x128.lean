import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 47626725887113417, 103, 3, 79, 5, 3, 47118561976288484, 11, 3, 5, 181, 3, 7, 24409276298703764, 3, 19968643573841627, 59, 3, 11, 5, 3, 137, 53, 3, 5, 331, 3, 127, 5809809276625976, 3, 89, 13, 3, 7, 5, 3, 97, 29, 3, 5, 7, 3, 19, 18054791495523947, 3, 21608338665326516, 373, 3, 26668800054262927, 5, 3, 11, 47608054851924008, 3, 5, 431, 3, 13, 17, 3, 41, 7, 3, 109, 5, 3, 29, 32745825027817467, 3, 5, 13, 3, 83, 11, 3, 7, 19342525651398976, 3, 26719095045213193, 5, 3, 61, 7, 3, 5, 47, 3, 23, 31, 3, 251, 414443790631312, 3, 37, 5, 3, 7, 35196098097405376, 3, 5, 25847320984213345, 3, 199, 7, 3, 30275580951588396, 11, 3, 3673945048762802, 5, 3, 13445173833626709, 12132190114511123, 3, 5, 131, 3, 7, 19, 3, 40763623755433969, 41877520210935117, 3, 40450923390021723, 5, 3, 17]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 46438 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp46438 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 371505≤d) (hi : d<372529) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<46438+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
