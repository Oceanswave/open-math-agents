import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [167, 11152197015947270, 3, 5, 16017809234774085, 3, 97, 17, 3, 113, 7, 3, 13, 5, 3, 71, 103, 3, 5, 89, 3, 19, 9704039274033747, 3, 7, 13, 3, 29, 5, 3, 14774684966591708, 7, 3, 5, 1268636232904975, 3, 61, 107, 3, 7285705738022422, 19, 3, 67, 5, 3, 7, 11, 3, 5, 421, 3, 13, 7, 3, 17109346589746652, 359, 3, 11, 5, 3, 13936581275754135, 431, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 32210 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp32210 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 257681≤d) (hi : d<258193) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<32210+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
