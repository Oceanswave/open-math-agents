import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 11, 7, 3, 17, 5, 3, 233, 19, 3, 5, 67, 3, 139, 131, 3, 7, 6996678454215465, 3, 5585979766305257, 5, 3, 61, 7, 3, 5, 197, 3, 41, 151, 3, 6125290025508151]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 27283 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp27283 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 218265≤d) (hi : d<218521) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<27283+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
