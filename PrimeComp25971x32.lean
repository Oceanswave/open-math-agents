import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5181042964708027, 3, 5, 31, 3, 7, 71, 3, 1747127748839226, 19, 3, 13, 5, 3, 47, 11, 3, 5, 257, 3, 337, 269, 3, 6433419971013645, 13, 3, 7, 5, 3, 8342526431411935, 8233386111654529, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 25971 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp25971 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 207769≤d) (hi : d<208025) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<25971+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
