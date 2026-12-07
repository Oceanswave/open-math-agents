import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values12287 : List ℕ := [3, 7, 5, 3, 2218161948610568, 17, 3, 5, 7, 3, 151, 3833638175698744, 3, 11, 1516682053197085, 3, 101, 5, 3, 19, 67, 3, 5, 4265602414474829, 3, 5149687369096515, 4462807600176890, 3, 13, 7, 3, 1644174034856383]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit12287 : primeBand 12287 values12287=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom12287 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 196593≤p) (hi : p<197105) : SquareGoal p := by
  apply primeBand_sound audit12287 pr mod (by omega)
  change p/16<12287+32
  omega
end PowerfulEuclid.Cube.Primitive
