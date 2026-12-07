import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [29, 5, 3, 2083282117693947, 7, 3, 5, 18499126781848076, 3, 47, 11, 3, 17, 373, 3, 6233078196625245, 5, 3, 7, 22169928346568908, 3, 5, 59, 3, 41, 7, 3, 19, 1259073457414718, 3, 101, 5, 3, 151, 13, 3, 5, 43, 3, 7, 13678252691567866, 3, 461, 11, 3, 13306792819970810, 5, 3, 179, 53, 3, 5, 67, 3, 11, 15436543353982952, 3, 17310445769661119, 29, 3, 7, 5, 3, 17]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 35282 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp35282 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 282257≤d) (hi : d<282769) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<35282+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
