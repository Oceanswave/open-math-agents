import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 59, 3, 47, 13, 3, 37, 1640867696193600, 3, 7, 5, 3, 17, 286808089043808, 3, 5, 7, 3, 12580599624686785, 4502103423265797, 3, 89, 5830897459391064, 3, 109, 5, 3, 263, 3320760088416756, 3, 5, 11, 3, 7877453071479289, 14798337250322074, 3, 71, 7, 3, 29, 5, 3, 11, 13, 3, 5, 17, 3, 14717826213893383, 157, 3, 7, 199, 3, 1013490756570242, 5, 3, 83, 7, 3, 5, 12691158729917762, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 31762 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp31762 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 254097≤d) (hi : d<254609) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<31762+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
