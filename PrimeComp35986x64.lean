import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 31, 5, 3, 18852279298810199, 17, 3, 5, 199, 3, 11, 18841672309149554, 3, 97, 7, 3, 149, 5, 3, 13, 15388607180472104, 3, 5, 271, 3, 1468121200982873, 19, 3, 7, 23, 3, 15755497199600426, 5, 3, 53, 7, 3, 5, 37, 3, 15876067094794812, 491, 3, 11, 22995170025515331, 3, 11291848022772587, 5, 3, 7, 29, 3, 5, 2562053628471073, 3, 373, 7, 3, 13, 9442990638905171, 3, 283, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 35986 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp35986 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 287889≤d) (hi : d<288401) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<35986+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
