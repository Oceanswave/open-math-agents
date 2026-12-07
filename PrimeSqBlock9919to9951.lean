import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values9919 : List ℕ := [5, 3, 181, 7, 3, 5, 379, 3, 29, 2540326653904015, 3, 2627426000625551, 19, 3, 103, 5, 3, 7, 287092751773915, 3, 5, 157, 3, 3765204748735934, 7, 3, 41, 11, 3, 2492837053146258, 5, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit9919 : primeBand 9919 values9919=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom9919 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 158705≤p) (hi : p<159217) : SquareGoal p := by
  apply primeBand_sound audit9919 pr mod (by omega)
  change p/16<9919+32
  omega
end PowerfulEuclid.Cube.Primitive
