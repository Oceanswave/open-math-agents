import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [8208686180419645, 3, 7, 5, 3, 1748495050036977, 307, 3, 5, 7, 3, 167, 13, 3, 383, 11, 3, 263, 5, 3, 37, 163, 3, 5, 23, 3, 11, 41, 3, 12153210041474197, 7, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 30195 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp30195 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 241561≤d) (hi : d<241817) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<30195+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
