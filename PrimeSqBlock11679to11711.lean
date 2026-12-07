import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values11679 : List ℕ := [5, 17, 3, 409, 107, 3, 31, 7, 3, 3985410231336808, 5, 3, 13, 2035767487907597, 3, 5, 11, 3, 17, 19, 3, 7, 2585572212849021, 3, 53, 5, 3, 11, 7, 3, 5, 1584594467498327]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit11679 : primeBand 11679 values11679=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom11679 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 186865≤p) (hi : p<187377) : SquareGoal p := by
  apply primeBand_sound audit11679 pr mod (by omega)
  change p/16<11679+32
  omega
end PowerfulEuclid.Cube.Primitive
