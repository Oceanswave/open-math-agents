import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values11423 : List ℕ := [3, 5, 17, 3, 7, 83, 3, 199, 11, 3, 2277272332236703, 5, 3, 67, 31, 3, 5, 3162147133531646, 3, 11, 2355118115064400, 3, 149, 43, 3, 7, 5, 3, 19, 97, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit11423 : primeBand 11423 values11423=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom11423 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 182769≤p) (hi : p<183281) : SquareGoal p := by
  apply primeBand_sound audit11423 pr mod (by omega)
  change p/16<11423+32
  omega
end PowerfulEuclid.Cube.Primitive
