import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 167, 10597110477240444, 3, 23, 5, 3, 7, 2625266358537283, 3, 5, 12637144031920581, 3, 37, 7, 3, 13, 11, 3, 6124634799394030, 5, 3, 17, 229, 3, 5, 19, 3, 7, 13, 3, 271]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 29203 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp29203 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 233625≤d) (hi : d<233881) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<29203+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
