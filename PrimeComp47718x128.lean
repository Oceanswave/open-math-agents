import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 15277307830378462, 17, 3, 5, 36258287293419573, 3, 191, 49623830357341212, 3, 41, 35260081612967276, 3, 7, 5, 3, 19, 31, 3, 5, 7, 3, 167, 30712618812587291, 3, 11, 23, 3, 8921140048103805, 5, 3, 21744503447280769, 73, 3, 5, 19, 3, 83, 13, 3, 27785004476978014, 7, 3, 107, 5, 3, 211, 11, 3, 5, 401, 3, 461, 17, 3, 7, 229, 3, 11, 5, 3, 28147296469635039, 7, 3, 5, 251, 3, 53, 431, 3, 17, 37, 3, 19, 5, 3, 7, 13, 3, 5, 11, 3, 61, 7, 3, 89, 281, 3, 27621298400335797, 5, 3, 11, 19, 3, 5, 23, 3, 7, 277, 3, 43503015916780733, 163, 3, 13, 5, 3, 46690759065477524, 157, 3, 5, 31, 3, 39110882028014455, 11, 3, 257, 13, 3, 7, 5, 3, 17, 35364207473640007, 3, 5, 7, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 47718 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp47718 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 381745≤d) (hi : d<382769) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<47718+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
