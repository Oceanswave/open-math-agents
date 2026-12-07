import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [29, 7, 3, 5, 13, 3, 461, 19, 3, 20362786636724616, 11706002308768767, 3, 89, 5, 3, 7, 43, 3, 5, 11, 3, 37, 7, 3, 29621650781326287, 9234026148451797, 3, 30638660246704972, 5, 3, 11, 359, 3, 5, 47, 3, 7, 17, 3, 73, 373, 3, 277, 5, 3, 19, 53, 3, 5, 20116364880830213, 3, 27217730245817267, 11, 3, 17, 229, 3, 7, 5, 3, 293, 17272168065919553, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 40850 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp40850 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 326801≤d) (hi : d<327313) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<40850+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
