import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values13396 : List ℕ := [23, 3, 463, 5, 3, 7, 9035865824365661, 3, 5, 5843753506454721, 3, 13, 7, 3, 2500167782970716, 11, 3, 317, 5, 3, 6436299709921462, 4962805026922424, 3, 5, 13, 3, 7, 293, 3, 79, 7891683272394638, 3, 3360329034055744, 5, 3, 17, 9398835817021183, 3, 5, 103, 3, 9576808154929008, 211, 3, 359, 109, 3, 7, 5, 3, 13, 7258228160191627, 3, 5, 7, 3, 31, 3871423009852222, 3, 11, 1014665830837549, 3, 8335729625866332, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit13396 : primeBand 13396 values13396=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom13396 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 214337≤p) (hi : p<215361) : SquareGoal p := by
  apply primeBand_sound audit13396 pr mod (by omega)
  change p/16<13396+64
  omega
end PowerfulEuclid.Cube.Primitive
