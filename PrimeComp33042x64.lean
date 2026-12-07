import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [31, 3, 549458409458538, 167, 3, 241, 5, 3, 17, 41, 3, 5, 13, 3, 67, 373, 3, 11, 7, 3, 59, 5, 3, 83, 893840456654807, 3, 5, 4307783935842623, 3, 23, 4830415959359653, 3, 7, 5695785349544696, 3, 71, 5, 3, 13, 7, 3, 5, 17, 3, 19, 18423560137722189, 3, 97, 101, 3, 11, 5, 3, 7, 9789111111991537, 3, 5, 11863017132241362, 3, 17, 7, 3, 31, 19]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 33042 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp33042 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 264337≤d) (hi : d<264849) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<33042+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
