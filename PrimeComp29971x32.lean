import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 347, 5, 3, 29, 41, 3, 5, 11, 3, 1882151647571943, 549296520343615, 3, 4238959012645093, 97, 3, 7, 5, 3, 11, 7330344787102528, 3, 5, 7, 3, 317, 12918686894472252, 3, 13, 107, 3, 4412986032704724]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 29971 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp29971 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 239769≤d) (hi : d<240025) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<29971+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
