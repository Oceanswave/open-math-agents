import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [17, 7, 3, 5, 11, 3, 7637461244863136, 113, 3, 13, 7109586657050981, 3, 31, 5, 3, 7, 67, 3, 5, 5598144504409253, 3, 41, 7, 3, 167, 23, 3, 19, 5, 3, 9735850946221658, 7928428033395518]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 26675 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp26675 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 213401≤d) (hi : d<213657) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<26675+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
