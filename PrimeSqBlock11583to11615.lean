import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values11583 : List ℕ := [241, 5, 3, 197, 13, 3, 5, 280640411865510, 3, 31, 251, 3, 7, 11, 3, 4476880902706800, 5, 3, 419, 7, 3, 5, 6286163929501631, 3, 11, 79, 3, 431, 37, 3, 13, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit11583 : primeBand 11583 values11583=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom11583 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 185329≤p) (hi : p<185841) : SquareGoal p := by
  apply primeBand_sound audit11583 pr mod (by omega)
  change p/16<11583+32
  omega
end PowerfulEuclid.Cube.Primitive
