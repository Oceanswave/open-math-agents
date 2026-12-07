import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 19, 11, 3, 5, 7, 3, 17, 31, 3, 9082578381448501, 3032854117442930, 3, 11, 5, 3, 7773560870149185, 9013236741834575, 3, 5, 19, 3, 29, 1781049245984515, 3, 13, 7, 3, 389, 5, 3, 2476336008463082]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 29779 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp29779 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 238233≤d) (hi : d<238489) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<29779+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
