import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values19273 : List ℕ := [401, 3, 67, 179, 3, 167, 5, 3, 7, 53, 3, 5, 11, 3, 421, 7, 3, 5463485677124147, 257, 3, 41, 5, 3, 11, 283, 3, 5, 10815079233177820, 3, 7, 25002903697663755, 3, 499, 103, 3, 15144437868204777, 5, 3, 31, 193, 3, 5, 43, 3, 19, 11, 3, 9753325898331398, 14251512658104182, 3, 7, 5, 3, 373, 109, 3, 5, 7, 3, 8541318745740840, 181, 3, 13, 19, 3, 277, 5, 3, 2554874661007606, 31, 3, 5, 14515415746461819, 3, 17, 13, 3, 79, 7, 3, 23, 5, 3, 61, 5861024595742455, 3, 5, 157, 3, 11, 59, 3, 7, 27518312926613371, 3, 431]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit19273 : primeBand 19273 values19273=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom19273 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 308369≤p) (hi : p<309905) : SquareGoal p := by
  apply primeBand_sound audit19273 pr mod (by omega)
  change p/16<19273+96
  omega
end PowerfulEuclid.Cube.Primitive
