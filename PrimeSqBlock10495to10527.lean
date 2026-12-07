import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values10495 : List ℕ := [13, 3, 1483894862426223, 23, 3, 43, 19, 3, 7, 5, 3, 107, 11, 3, 5, 7, 3, 4244485389364083, 59, 3, 83, 113, 3, 11, 5, 3, 13, 4712980670053684, 3, 5, 47, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit10495 : primeBand 10495 values10495=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom10495 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 167921≤p) (hi : p<168433) : SquareGoal p := by
  apply primeBand_sound audit10495 pr mod (by omega)
  change p/16<10495+32
  omega
end PowerfulEuclid.Cube.Primitive
