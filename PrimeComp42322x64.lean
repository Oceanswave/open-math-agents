import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 547, 3, 17694210735911184, 53, 3, 29, 397, 3, 11, 5, 3, 7, 13, 3, 5, 19, 3, 47, 7, 3, 2640858603340108, 16373600271215342, 3, 16799775806535952, 5, 3, 137, 37, 3, 5, 11, 3, 7, 6478613401412100, 3, 317, 109, 3, 13, 5, 3, 11, 17, 3, 5, 67, 3, 43, 61, 3, 18606666080391010, 13, 3, 7, 5, 3, 53, 20451066123195990, 3, 5, 7, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 42322 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp42322 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 338577≤d) (hi : d<339089) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<42322+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
