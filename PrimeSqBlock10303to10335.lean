import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values10303 : List ℕ := [17, 3, 3807437402232445, 269, 3, 131, 5, 3, 19, 139, 3, 5, 3026045812236344, 3, 383, 3876498856732893, 3, 11, 7, 3, 331, 5, 3, 13, 1357298768505514, 3, 5, 19, 3, 3885576281140366, 29, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit10303 : primeBand 10303 values10303=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom10303 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 164849≤p) (hi : p<165361) : SquareGoal p := by
  apply primeBand_sound audit10303 pr mod (by omega)
  change p/16<10303+32
  omega
end PowerfulEuclid.Cube.Primitive
