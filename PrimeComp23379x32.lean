import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 3, 1355748316392963, 13, 3, 2035767487907597, 4961464152297165, 3, 223, 5, 3, 11, 1241011685405160, 3, 5, 17, 3, 19, 610537007099826, 3, 583222616990742, 7, 3, 2585572212849021, 5, 3, 113, 53, 3, 5, 5271978220564196, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 23379 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp23379 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 187033≤d) (hi : d<187289) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<23379+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
