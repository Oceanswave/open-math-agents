import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [12084089297744840, 419, 3, 18652939152149249, 5, 3, 23, 277, 3, 5, 139, 3, 9237515628842308, 41, 3, 17, 7, 3, 6284579129601072, 5, 3, 173, 13, 3, 5, 47, 3, 137, 6415955611005472, 3, 7, 43, 3, 191, 5, 3, 2607170641361297, 7, 3, 5, 491, 3, 12198782630438079, 29, 3, 83, 151, 3, 13, 5, 3, 7, 11, 3, 5, 16956533387084318, 3, 193, 7, 3, 7605542591950072, 13, 3, 11]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 34514 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp34514 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 276113≤d) (hi : d<276625) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<34514+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
