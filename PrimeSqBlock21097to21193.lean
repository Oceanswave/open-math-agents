import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values21097 : List ℕ := [41, 3, 5, 11, 3, 3359840165307248, 13, 3, 6928866857254052, 893817718358391, 3, 7, 5, 3, 11, 17962062675329909, 3, 5, 7, 3, 32795433805376788, 71, 3, 37, 29, 3, 27519994631600658, 5, 3, 15272658929324055, 37580058307802362, 3, 5, 149, 3, 17, 11, 3, 28483075675043716, 7, 3, 41, 5, 3, 19, 13, 3, 5, 33947623189282363, 3, 23, 6026110755912087, 3, 7, 67, 3, 28967007234771512, 5, 3, 21004739584117142, 7, 3, 5, 19, 3, 547, 17694210735911184, 3, 397, 11, 3, 13, 5, 3, 7, 2640858603340108, 3, 5, 137, 3, 11, 7, 3, 109, 13, 3, 17, 5, 3, 61, 18606666080391010, 3, 5, 53, 3, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit21097 : primeBand 21097 values21097=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom21097 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 337553≤p) (hi : p<339089) : SquareGoal p := by
  apply primeBand_sound audit21097 pr mod (by omega)
  change p/16<21097+96
  omega
end PowerfulEuclid.Cube.Primitive
