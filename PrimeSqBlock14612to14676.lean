import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values14612 : List ℕ := [3, 229, 5, 3, 13, 271, 3, 5, 9928733383312249, 3, 179, 6240550420953390, 3, 29, 7, 3, 43, 5, 3, 131, 11, 3, 5, 3378945656302391, 3, 6679451321792327, 17, 3, 7, 73, 3, 11, 5, 3, 89, 7, 3, 5, 157, 3, 67, 97, 3, 13, 421, 3, 1436826922572309, 5, 3, 7, 19, 3, 5, 11, 3, 11570455364729383, 7, 3, 8238248033476297, 43, 3, 10364484369916830, 5, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit14612 : primeBand 14612 values14612=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom14612 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 233793≤p) (hi : p<234817) : SquareGoal p := by
  apply primeBand_sound audit14612 pr mod (by omega)
  change p/16<14612+64
  omega
end PowerfulEuclid.Cube.Primitive
