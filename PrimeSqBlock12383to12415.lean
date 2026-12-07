import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values12383 : List ℕ := [3, 5, 71, 3, 112832896112267, 11, 3, 2725108346142656, 4682615052830500, 3, 7, 5, 3, 2531355739206160, 139, 3, 5, 7, 3, 61, 191, 3, 41, 13, 3, 2422915886486611, 5, 3, 17, 1903343380443516, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit12383 : primeBand 12383 values12383=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom12383 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 198129≤p) (hi : p<198641) : SquareGoal p := by
  apply primeBand_sound audit12383 pr mod (by omega)
  change p/16<12383+32
  omega
end PowerfulEuclid.Cube.Primitive
