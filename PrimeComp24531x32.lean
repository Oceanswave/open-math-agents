import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [443, 3, 5, 7, 3, 19, 73, 3, 13, 137, 3, 6598854568505948, 5, 3, 11, 131, 3, 5, 277, 3, 197, 13, 3, 37, 7, 3, 71, 5, 3, 61, 23, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 24531 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp24531 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 196249≤d) (hi : d<196505) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<24531+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
