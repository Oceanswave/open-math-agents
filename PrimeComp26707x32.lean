import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 17, 3, 7, 11, 3, 6090117004823378, 3735825735186801, 3, 6084045325935994, 5, 3, 181, 19, 3, 5, 439, 3, 17, 29, 3, 2700448914392567, 281, 3, 7, 5, 3, 1584980295832512, 13, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 26707 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp26707 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 213657≤d) (hi : d<213913) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<26707+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
