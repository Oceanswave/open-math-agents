import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values12159 : List ℕ := [5, 29, 3, 7, 2333467768492647, 3, 59, 37, 3, 11, 5, 3, 193, 13, 3, 5, 83, 3, 23, 271, 3, 53, 31, 3, 7, 5, 3, 1171349741338266, 227, 3, 5, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit12159 : primeBand 12159 values12159=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom12159 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 194545≤p) (hi : p<195057) : SquareGoal p := by
  apply primeBand_sound audit12159 pr mod (by omega)
  change p/16<12159+32
  omega
end PowerfulEuclid.Cube.Primitive
