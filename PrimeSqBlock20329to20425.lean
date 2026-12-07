import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values20329 : List ℕ := [5, 3, 7, 61, 3, 5, 73, 3, 71, 7, 3, 503, 11, 3, 19, 5, 3, 20950451891829023, 43, 3, 5, 17, 3, 7, 137, 3, 13770616647799589, 12321277528183065, 3, 14015140723790990, 5, 3, 11989629049607236, 13, 3, 5, 23, 3, 17, 27720742611359585, 3, 15334981700843061, 397, 3, 7, 5, 3, 97, 79, 3, 5, 7, 3, 24225520760587081, 101, 3, 11, 439, 3, 13, 5, 3, 27315007799486633, 83, 3, 5, 47, 3, 31660286064908227, 8995004451942030, 3, 19, 7, 3, 2893774100865385, 5, 3, 9643518503240682, 11, 3, 5, 2200631084119432, 3, 11152015301724156, 8525304237451494, 3, 7, 4956996349588646, 3, 11, 5, 3, 14752296885347234, 7, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit20329 : primeBand 20329 values20329=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom20329 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 325265≤p) (hi : p<326801) : SquareGoal p := by
  apply primeBand_sound audit20329 pr mod (by omega)
  change p/16<20329+96
  omega
end PowerfulEuclid.Cube.Primitive
