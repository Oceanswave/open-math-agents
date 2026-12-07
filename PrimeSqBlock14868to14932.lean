import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values14868 : List ℕ := [23, 5, 3, 7, 149, 3, 5, 4963380738302027, 3, 103, 7, 3, 10328391178542019, 457, 3, 53, 5, 3, 29, 313, 3, 5, 19, 3, 7, 17, 3, 3032854117442930, 11, 3, 9013236741834575, 5, 3, 1781049245984515, 13, 3, 5, 2476336008463082, 3, 11, 7480266999514115, 3, 17, 227, 3, 7, 5, 3, 12457924190360937, 9609675982032419, 3, 5, 7, 3, 257, 113, 3, 6807834562292562, 79, 3, 13, 5, 3, 4129734049823161]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit14868 : primeBand 14868 values14868=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom14868 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 237889≤p) (hi : p<238913) : SquareGoal p := by
  apply primeBand_sound audit14868 pr mod (by omega)
  change p/16<14868+64
  omega
end PowerfulEuclid.Cube.Primitive
