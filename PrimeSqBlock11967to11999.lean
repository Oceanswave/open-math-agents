import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values11967 : List ℕ := [4841181774500500, 53, 3, 11, 6692646382496826, 3, 7, 5, 3, 89, 13, 3, 5, 7, 3, 47, 19, 3, 113, 17, 3, 59, 5, 3, 173, 11, 3, 5, 31, 3, 6331250369475831, 13321258778916]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit11967 : primeBand 11967 values11967=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom11967 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 191473≤p) (hi : p<191985) : SquareGoal p := by
  apply primeBand_sound audit11967 pr mod (by omega)
  change p/16<11967+32
  omega
end PowerfulEuclid.Cube.Primitive
