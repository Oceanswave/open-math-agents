import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values11295 : List ℕ := [127, 149, 3, 41, 5, 3, 7, 67, 3, 5, 277, 3, 113, 7, 3, 11, 137, 3, 31, 5, 3, 331, 43, 3, 5, 71, 3, 7, 17, 3, 4481606819106052, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit11295 : primeBand 11295 values11295=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom11295 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 180721≤p) (hi : p<181233) : SquareGoal p := by
  apply primeBand_sound audit11295 pr mod (by omega)
  change p/16<11295+32
  omega
end PowerfulEuclid.Cube.Primitive
