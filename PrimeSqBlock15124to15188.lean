import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values15124 : List ℕ := [5, 3, 31, 11, 3, 5, 7, 3, 197, 6945543685533294, 3, 4383838829327459, 13, 3, 11, 5, 3, 1546379198596945, 12983125429591524, 3, 5, 443, 3, 29, 17, 3, 223, 7, 3, 3383265553215234, 5, 3, 19, 31, 3, 5, 11, 3, 13, 37, 3, 7, 151, 3, 6849469178989938, 5, 3, 11, 7, 3, 5, 13, 3, 139, 47, 3, 89, 293, 3, 277, 5, 3, 7, 43]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit15124 : primeBand 15124 values15124=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom15124 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 241985≤p) (hi : p<243009) : SquareGoal p := by
  apply primeBand_sound audit15124 pr mod (by omega)
  change p/16<15124+64
  omega
end PowerfulEuclid.Cube.Primitive
