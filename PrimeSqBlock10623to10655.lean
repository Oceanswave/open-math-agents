import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values10623 : List ℕ := [29, 5, 3, 17, 193, 3, 5, 2018408296173272, 3, 67, 61, 3, 263, 7, 3, 13, 5, 3, 89, 41, 3, 5, 181, 3, 2511212788244399, 1020774738430756, 3, 7, 13, 3, 19, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit10623 : primeBand 10623 values10623=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom10623 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 169969≤p) (hi : p<170481) : SquareGoal p := by
  apply primeBand_sound audit10623 pr mod (by omega)
  change p/16<10623+32
  omega
end PowerfulEuclid.Cube.Primitive
