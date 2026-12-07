import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 7, 3, 23, 17, 3, 11, 29, 3, 31, 5, 3, 6408384268391568, 379, 3, 5, 43, 3, 103, 13, 3, 17, 7, 3, 13461244907455125, 5, 3, 127, 11, 3, 5, 157, 3, 2718560096383488, 271, 3, 7, 137, 3, 11, 5, 3, 12034547251867602, 7, 3, 5, 11516750757176197, 3, 409, 23, 3, 2127504928916302, 79, 3, 11919530203683515, 5, 3, 7, 13, 3, 5, 11, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 32722 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp32722 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 261777≤d) (hi : d<262289) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<32722+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
