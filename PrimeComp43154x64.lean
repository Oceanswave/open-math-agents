import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 13, 3, 11, 5, 3, 449, 7, 3, 5, 127, 3, 19308692481703325, 151, 3, 241, 29, 3, 137, 5, 3, 7, 89, 3, 5, 11, 3, 13, 7, 3, 35949145456386540, 173, 3, 47, 5, 3, 11, 23, 3, 5, 13, 3, 7, 4906965175048471, 3, 17, 852714956081442, 3, 37, 5, 3, 421, 179, 3, 5, 23455120117180876, 3, 5734740504097229, 11, 3, 23, 227, 3, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 43154 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp43154 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 345233≤d) (hi : d<345745) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<43154+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
