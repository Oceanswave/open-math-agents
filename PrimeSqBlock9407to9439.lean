import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values9407 : List ℕ := [3, 109, 5, 3, 7, 41, 3, 5, 97, 3, 23, 7, 3, 1809020454018468, 307, 3, 1109202225056087, 5, 3, 67, 620345185051351, 3, 5, 2488977517465590, 3, 7, 738512918919828, 3, 1991701812720761, 17, 3, 2599778986123052]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit9407 : primeBand 9407 values9407=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom9407 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 150513≤p) (hi : p<151025) : SquareGoal p := by
  apply primeBand_sound audit9407 pr mod (by omega)
  change p/16<9407+32
  omega
end PowerfulEuclid.Cube.Primitive
