import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values9823 : List ℕ := [73, 3, 11, 1673802075332257, 3, 67, 5, 3, 7, 13, 3, 5, 37, 3, 1234730300576144, 7, 3, 29, 815633599466156, 3, 1069293148925568, 5, 3, 263, 11, 3, 5, 359, 3, 7, 2269338635957268, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit9823 : primeBand 9823 values9823=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom9823 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 157169≤p) (hi : p<157681) : SquareGoal p := by
  apply primeBand_sound audit9823 pr mod (by omega)
  change p/16<9823+32
  omega
end PowerfulEuclid.Cube.Primitive
