import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values10047 : List ℕ := [593895594582390, 7, 3, 401, 1152906589795876, 3, 13, 5, 3, 11, 37, 3, 5, 53, 3, 7, 89418946787476, 3, 17, 13, 3, 41, 5, 3, 218677442253564, 29, 3, 5, 271700298760635, 3, 3975256673494683, 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit10047 : primeBand 10047 values10047=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom10047 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 160753≤p) (hi : p<161265) : SquareGoal p := by
  apply primeBand_sound audit10047 pr mod (by omega)
  change p/16<10047+32
  omega
end PowerfulEuclid.Cube.Primitive
