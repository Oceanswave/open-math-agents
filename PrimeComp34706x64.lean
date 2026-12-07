import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [101, 2555368573644537, 3, 11, 71, 3, 7, 5, 3, 167, 17, 3, 5, 7, 3, 89, 229, 3, 6383894021229042, 83, 3, 23, 5, 3, 109, 11, 3, 5, 241, 3, 5738757170576260, 12687749700345806, 3, 19, 7, 3, 11, 5, 3, 15262061203473098, 233, 3, 5, 1328753398691569, 3, 317, 3791971787032113, 3, 7, 9357198690207149, 3, 13, 5, 3, 29, 7, 3, 5, 11, 3, 37, 17, 3, 349]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 34706 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp34706 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 277649≤d) (hi : d<278161) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<34706+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
