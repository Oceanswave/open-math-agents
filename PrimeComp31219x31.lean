import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 379, 13, 3, 5, 19, 3, 7, 131, 3, 966995930919493, 433, 3, 8503215467718013, 5, 3, 166167601640525, 283, 3, 5, 83, 3, 293, 109, 3, 11, 181, 3, 7, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 31219 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp31219 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 249753≤d) (hi : d<250001) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<31219+31
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
