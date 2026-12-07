import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [263, 3, 5, 13, 3, 137, 7, 3, 23, 29, 3, 47, 5, 3, 1903432068041646, 1728348338556864, 3, 5, 8792008261915427, 3, 7, 17, 3, 4606042455292917, 11, 3, 9544560052148998, 5, 3, 13, 59, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 28371 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp28371 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 226969≤d) (hi : d<227225) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<28371+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
