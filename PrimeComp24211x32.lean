import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 7, 5, 3, 11, 23, 3, 5, 7, 3, 37, 107, 3, 5466472643375556, 43, 3, 13, 5, 3, 4241563200043913, 149, 3, 5, 784387746804146, 3, 41, 11, 3, 23, 7, 3, 292124432448654]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 24211 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp24211 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 193689≤d) (hi : d<193945) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<24211+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
