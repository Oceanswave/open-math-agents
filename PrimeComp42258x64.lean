import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 149, 151, 3, 5, 17, 3, 11, 20627822018446573, 3, 793146089638054, 28483075675043716, 3, 7, 5, 3, 127, 41, 3, 5, 7, 3, 17, 19, 3, 13, 43, 3, 14670374873181051, 5, 3, 33947623189282363, 193, 3, 5, 23, 3, 6026110755912087, 13, 3, 11, 7, 3, 67, 5, 3, 107, 28967007234771512, 3, 5, 2951335984477977, 3, 31, 21004739584117142, 3, 7, 17, 3, 23, 5, 3, 19, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 42258 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp42258 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 338065≤d) (hi : d<338577) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<42258+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
