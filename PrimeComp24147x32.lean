import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [23, 3, 7, 1619782383607323, 3, 47, 5, 3, 173, 7, 3, 5, 17, 3, 283, 13, 3, 79, 97, 3, 5803184713931243, 5, 3, 7, 11, 3, 5, 5893416279665592, 3, 17, 7, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 24147 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp24147 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 193177≤d) (hi : d<193433) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<24147+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
