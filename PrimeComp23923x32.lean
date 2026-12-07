import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 43, 7, 3, 79, 5, 3, 1219157186276017, 884354861582597, 3, 5, 4841181774500500, 3, 53, 2501325550443708, 3, 7, 11, 3, 6692646382496826, 5, 3, 818765505738257, 7, 3, 5, 41, 3, 11, 89, 3, 13]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 23923 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp23923 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 191385≤d) (hi : d<191641) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<23923+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
