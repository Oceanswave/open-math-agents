import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 157, 3, 5, 13, 3, 11, 7, 3, 131, 23, 3, 331, 5, 3, 317, 29, 3, 5, 1361225434827770, 3, 7, 3440950296201354, 3, 349, 31, 3, 433, 5, 3, 13, 337]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 24275 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp24275 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 194201≤d) (hi : d<194457) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<24275+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
