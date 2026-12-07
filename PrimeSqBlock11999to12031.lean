import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values11999 : List ℕ := [3, 101, 7, 3, 11, 5, 3, 514621869549476, 2066173445731509, 3, 5, 5972358624458671, 3, 5224866222213476, 73, 3, 7, 13, 3, 37, 5, 3, 19, 7, 3, 5, 11, 3, 199, 223, 3, 71]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit11999 : primeBand 11999 values11999=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom11999 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 191985≤p) (hi : p<192497) : SquareGoal p := by
  apply primeBand_sound audit11999 pr mod (by omega)
  change p/16<11999+32
  omega
end PowerfulEuclid.Cube.Primitive
