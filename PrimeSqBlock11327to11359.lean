import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values11327 : List ℕ := [3, 211, 5, 3, 4402470439230795, 11, 3, 5, 2962898174423618, 3, 19, 4923563909764145, 3, 13, 4085860166880220, 3, 7, 5, 3, 3626947004992942, 4410007319700174, 3, 5, 7, 3, 37, 13, 3, 97, 19, 3, 4681639943891686]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit11327 : primeBand 11327 values11327=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom11327 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 181233≤p) (hi : p<181745) : SquareGoal p := by
  apply primeBand_sound audit11327 pr mod (by omega)
  change p/16<11327+32
  omega
end PowerfulEuclid.Cube.Primitive
