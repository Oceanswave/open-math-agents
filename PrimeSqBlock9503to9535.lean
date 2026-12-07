import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values9503 : List ℕ := [3, 5, 2997088024279104, 3, 13, 149, 3, 59, 43, 3, 19, 5, 3, 7, 11, 3, 5, 13, 3, 131, 7, 3, 257, 25746110013773, 3, 11, 5, 3, 73, 19, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit9503 : primeBand 9503 values9503=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom9503 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 152049≤p) (hi : p<152561) : SquareGoal p := by
  apply primeBand_sound audit9503 pr mod (by omega)
  change p/16<9503+32
  omega
end PowerfulEuclid.Cube.Primitive
