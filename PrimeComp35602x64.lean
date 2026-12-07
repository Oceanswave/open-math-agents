import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 7191250968548416, 3, 443, 7911856404553494, 3, 113, 11248493855153541, 3, 7669983734619176, 5, 3, 7, 499, 3, 5, 79, 3, 9490878995969255, 7, 3, 23, 103, 3, 421, 5, 3, 29, 2418775599327629, 3, 5, 17, 3, 7, 137, 3, 9844510291725378, 1696359962522113, 3, 389, 5, 3, 1423257819336667, 31, 3, 5, 53, 3, 17, 223, 3, 13, 11, 3, 7, 5, 3, 2879111940364098, 22073702773332745, 3, 5, 7, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 35602 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp35602 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 284817≤d) (hi : d<285329) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<35602+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
