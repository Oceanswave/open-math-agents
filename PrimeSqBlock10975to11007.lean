import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values10975 : List ℕ := [179777873370829, 3, 2816747217920429, 4219882698290717, 3, 11, 23, 3, 17, 5, 3, 7, 367, 3, 5, 101, 3, 5024232774377385, 7, 3, 19, 4318668874137757, 3, 149, 5, 3, 1804307449471886, 11, 3, 5, 1628156554411234, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit10975 : primeBand 10975 values10975=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom10975 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 175601≤p) (hi : p<176113) : SquareGoal p := by
  apply primeBand_sound audit10975 pr mod (by omega)
  change p/16<10975+32
  omega
end PowerfulEuclid.Cube.Primitive
