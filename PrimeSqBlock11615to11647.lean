import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values11615 : List ℕ := [3, 7, 2179414680247989, 3, 5, 89, 3, 19, 7, 3, 23, 13, 3, 2342827736754875, 5, 3, 3396642064698544, 3800128360929865, 3, 5, 5328968667470807, 3, 7, 29, 3, 11, 19, 3, 311, 5, 3, 17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit11615 : primeBand 11615 values11615=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom11615 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 185841≤p) (hi : p<186353) : SquareGoal p := by
  apply primeBand_sound audit11615 pr mod (by omega)
  change p/16<11615+32
  omega
end PowerfulEuclid.Cube.Primitive
