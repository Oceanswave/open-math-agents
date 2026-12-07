import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values17449 : List ℕ := [5, 3, 31, 103, 3, 5, 19, 3, 37, 523434100724650, 3, 17, 7, 3, 13, 5, 3, 43, 23, 3, 5, 11, 3, 20217240705816983, 263, 3, 7, 13, 3, 10553835832226953, 5, 3, 11, 7, 3, 5, 4633619447094993, 3, 83, 73, 3, 23, 11776582128685330, 3, 19, 5, 3, 7, 71, 3, 5, 10294798729203933, 3, 13, 7, 3, 379, 2744120543254216, 3, 20373146434999749, 5, 3, 17, 19, 3, 5, 13, 3, 7, 127, 3, 7530474997948360, 14966579942262506, 3, 181, 5, 3, 61, 173, 3, 5, 41, 3, 6414741250380605, 53, 3, 4443552340457138, 11, 3, 7, 5, 3, 13, 3168717992064238, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit17449 : primeBand 17449 values17449=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom17449 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 279185≤p) (hi : p<280721) : SquareGoal p := by
  apply primeBand_sound audit17449 pr mod (by omega)
  change p/16<17449+96
  omega
end PowerfulEuclid.Cube.Primitive
