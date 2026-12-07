import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values10687 : List ℕ := [101, 3, 5, 13, 3, 7, 31, 3, 211, 53, 3, 580172215499685, 5, 3, 131, 1703405752038617, 3, 5, 11, 3, 163, 2477358195414691, 3, 19, 17, 3, 7, 5, 3, 11, 1287805033467007, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit10687 : primeBand 10687 values10687=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom10687 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 170993≤p) (hi : p<171505) : SquareGoal p := by
  apply primeBand_sound audit10687 pr mod (by omega)
  change p/16<10687+32
  omega
end PowerfulEuclid.Cube.Primitive
