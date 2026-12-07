import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values15572 : List ℕ := [3, 17, 5, 3, 3451558777042896, 5363603390712606, 3, 5, 71, 3, 29, 4486137235261921, 3, 7, 3989293887300967, 3, 443, 5, 3, 13, 7, 3, 5, 14682539268800525, 3, 163, 103, 3, 11, 47, 3, 41, 5, 3, 7, 17, 3, 5, 379, 3, 19, 7, 3, 433, 8503215467718013, 3, 283, 5, 3, 109, 11, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit15572 : primeBand 15572 values15572=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom15572 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 249153≤p) (hi : p<250001) : SquareGoal p := by
  apply primeBand_sound audit15572 pr mod (by omega)
  change p/16<15572+53
  omega
end PowerfulEuclid.Cube.Primitive
