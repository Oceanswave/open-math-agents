import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values9791 : List ℕ := [3, 11, 13, 3, 53, 7, 3, 19, 5, 3, 478553337451415, 3614391032932412, 3, 5, 59, 3, 196464774533605, 23, 3, 7, 29, 3, 197, 5, 3, 908382051280588, 7, 3, 5, 47, 3, 41]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit9791 : primeBand 9791 values9791=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom9791 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 156657≤p) (hi : p<157169) : SquareGoal p := by
  apply primeBand_sound audit9791 pr mod (by omega)
  change p/16<9791+32
  omega
end PowerfulEuclid.Cube.Primitive
