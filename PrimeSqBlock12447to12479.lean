import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values12447 : List ℕ := [1491612087959583, 151, 3, 29, 73, 3, 23, 5, 3, 7, 1153709154514826, 3, 5, 31, 3, 17, 7, 3, 11, 6597568057012471, 3, 1598523289527632, 5, 3, 13, 431, 3, 5, 130381787774245, 3, 7, 43]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit12447 : primeBand 12447 values12447=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom12447 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 199153≤p) (hi : p<199665) : SquareGoal p := by
  apply primeBand_sound audit12447 pr mod (by omega)
  change p/16<12447+32
  omega
end PowerfulEuclid.Cube.Primitive
