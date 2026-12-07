import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values11807 : List ℕ := [3, 13, 5, 3, 59, 7, 3, 5, 91213180390044, 3, 71, 173, 3, 379, 13, 3, 5512668982712582, 5, 3, 7, 11, 3, 5, 191, 3, 23, 7, 3, 914432634891755, 1681334640888974, 3, 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit11807 : primeBand 11807 values11807=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom11807 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 188913≤p) (hi : p<189425) : SquareGoal p := by
  apply primeBand_sound audit11807 pr mod (by omega)
  change p/16<11807+32
  omega
end PowerfulEuclid.Cube.Primitive
