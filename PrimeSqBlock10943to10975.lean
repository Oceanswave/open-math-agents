import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values10943 : List ℕ := [3, 5, 37, 3, 11, 47, 3, 13, 7, 3, 173, 5, 3, 307, 19, 3, 5, 5122498992879878, 3, 3695982766022678, 13, 3, 7, 17, 3, 113, 5, 3, 29, 7, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit10943 : primeBand 10943 values10943=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom10943 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 175089≤p) (hi : p<175601) : SquareGoal p := by
  apply primeBand_sound audit10943 pr mod (by omega)
  change p/16<10943+32
  omega
end PowerfulEuclid.Cube.Primitive
