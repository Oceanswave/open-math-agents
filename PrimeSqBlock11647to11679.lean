import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values11647 : List ℕ := [331, 3, 5, 53, 3, 13, 47, 3, 1045674745648520, 283, 3, 7, 5, 3, 43, 11, 3, 5, 7, 3, 29, 5634682491278983, 3, 61, 23, 3, 11, 5, 3, 127, 83, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit11647 : primeBand 11647 values11647=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom11647 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 186353≤p) (hi : p<186865) : SquareGoal p := by
  apply primeBand_sound audit11647 pr mod (by omega)
  change p/16<11647+32
  omega
end PowerfulEuclid.Cube.Primitive
