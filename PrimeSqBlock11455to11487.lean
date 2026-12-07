import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values11455 : List ℕ := [7, 3, 13, 5689792838551419, 3, 3712223662768447, 303332933738292, 3, 37, 5, 3, 383, 530555988257638, 3, 5, 13, 3, 173, 2013434588496298, 3, 11, 7, 3, 103, 5, 3, 6012282740752543, 1954634728106983, 3, 5, 1596609015360079, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit11455 : primeBand 11455 values11455=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom11455 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 183281≤p) (hi : p<183793) : SquareGoal p := by
  apply primeBand_sound audit11455 pr mod (by omega)
  change p/16<11455+32
  omega
end PowerfulEuclid.Cube.Primitive
