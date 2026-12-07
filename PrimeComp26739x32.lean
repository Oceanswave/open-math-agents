import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 3, 6205384774735367, 349, 3, 4839954105603740, 11, 3, 1668554174903282, 5, 3, 173, 7864881313391096, 3, 5, 5862784978164805, 3, 11, 83, 3, 19, 7, 3, 13, 5, 3, 277, 8580097158691039, 3, 5, 23, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 26739 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp26739 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 213913≤d) (hi : d<214169) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<26739+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
