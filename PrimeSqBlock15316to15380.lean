import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values15316 : List ℕ := [41, 3, 13, 5, 3, 29, 67, 3, 5, 11, 3, 19, 23, 3, 61, 13, 3, 7, 5, 3, 11, 211, 3, 5, 7, 3, 9983812284917640, 31, 3, 2662549648964364, 19, 3, 37, 5, 3, 23, 17, 3, 5, 271177001383371, 3, 13, 11, 3, 53, 7, 3, 409, 5, 3, 47, 71, 3, 5, 13, 3, 419, 223, 3, 7, 10299722372212556, 3, 11847477120733374, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit15316 : primeBand 15316 values15316=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom15316 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 245057≤p) (hi : p<246081) : SquareGoal p := by
  apply primeBand_sound audit15316 pr mod (by omega)
  change p/16<15316+64
  omega
end PowerfulEuclid.Cube.Primitive
