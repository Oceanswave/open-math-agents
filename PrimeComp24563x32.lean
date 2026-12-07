import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 41, 3, 59, 11, 3, 7, 7107768607925150, 3, 53, 5, 3, 47, 7, 3, 5, 31, 3, 29, 2218161948610568, 3, 17, 7463959604725563, 3, 239, 5, 3, 7, 13, 3, 5, 151]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 24563 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp24563 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 196505≤d) (hi : d<196761) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<24563+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
