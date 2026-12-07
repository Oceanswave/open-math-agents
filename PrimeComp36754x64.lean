import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 11, 7, 3, 5, 13, 3, 29, 31, 3, 37, 197, 3, 223, 5, 3, 7, 11958869238338629, 3, 5, 23, 3, 239, 7, 3, 59, 6987849979891022, 3, 41, 5, 3, 13, 10048092732703931, 3, 5, 13385709779592347, 3, 7, 12835418308273181, 3, 24148156296554353, 47, 3, 23, 5, 3, 83, 37, 3, 5, 79, 3, 523, 17, 3, 389, 11, 3, 7, 5, 3, 53, 21831567025741410, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 36754 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp36754 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 294033≤d) (hi : d<294545) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<36754+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
