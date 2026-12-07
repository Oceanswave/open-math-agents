import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 28330761395966759, 7, 3, 5, 19, 3, 842995147412076, 107, 3, 37106757916137821, 331, 3, 11, 5, 3, 7, 20091145549594560, 3, 5, 349, 3, 15387300826894181, 7, 3, 32048447988252409, 13376407150297712, 3, 8054637749817988, 5, 3, 17, 13, 3, 5, 11, 3, 7, 22647916831877283, 3, 71, 337, 3, 19, 5, 3, 11, 397, 3, 5, 191, 3, 2217780680750409, 4751026214569229, 3, 479, 1100284744032547, 3, 7, 5, 3, 37, 19, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 43474 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp43474 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 347793≤d) (hi : d<348305) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<43474+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
