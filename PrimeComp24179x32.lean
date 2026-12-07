import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [4837743668962328, 6501079770868382, 3, 11, 5, 3, 163, 181, 3, 5, 2465674773264570, 3, 7, 103, 3, 19, 41, 3, 2230224094820953, 5, 3, 5232711003615538, 13, 3, 5, 11, 3, 1355097704701483, 31, 3, 293, 17]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 24179 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp24179 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 193433≤d) (hi : d<193689) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<24179+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
