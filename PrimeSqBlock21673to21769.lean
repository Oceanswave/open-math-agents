import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values21673 : List ℕ := [19, 3, 7, 17, 3, 20768490756763511, 5, 3, 263, 7, 3, 5, 6424160244218115, 3, 67, 13, 3, 24849274515445313, 34398560890969122, 3, 17, 5, 3, 7, 359, 3, 5, 41206721418980568, 3, 31204173004119952, 7, 3, 11, 17558357113377729, 3, 11001565374209292, 5, 3, 19, 37, 3, 5, 157, 3, 7, 6549238325850104, 3, 53, 227, 3, 43, 5, 3, 149, 11, 3, 5, 19, 3, 463, 31541528559718858, 3, 61, 457, 3, 7, 5, 3, 107, 37106757916137821, 3, 5, 7, 3, 349, 15387300826894181, 3, 13376407150297712, 8054637749817988, 3, 13, 5, 3, 22647916831877283, 71, 3, 5, 11, 3, 191, 2217780680750409, 3, 1100284744032547, 7, 3, 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit21673 : primeBand 21673 values21673=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom21673 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 346769≤p) (hi : p<348305) : SquareGoal p := by
  apply primeBand_sound audit21673 pr mod (by omega)
  change p/16<21673+96
  omega
end PowerfulEuclid.Cube.Primitive
