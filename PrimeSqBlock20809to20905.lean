import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values20809 : List ℕ := [5, 3, 433, 17856124810790644, 3, 5, 24400817524661099, 3, 13, 19, 3, 43, 7, 3, 211, 5, 3, 17, 22725152428501265, 3, 5, 13, 3, 149, 257, 3, 7, 11, 3, 59, 5, 3, 25080078519595216, 7, 3, 5, 197, 3, 11, 23, 3, 271, 41, 3, 109, 5, 3, 7, 9545082275459348, 3, 5, 17, 3, 23218472493401282, 7, 3, 47, 32306795820021874, 3, 233, 5, 3, 23, 53, 3, 5, 19, 3, 7, 30368491562579587, 3, 11, 61, 3, 67, 5, 3, 10780582197332444, 179, 3, 5, 83, 3, 31, 11207469289199802, 3, 13, 367, 3, 7, 5, 3, 137, 11, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit20809 : primeBand 20809 values20809=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom20809 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 332945≤p) (hi : p<334481) : SquareGoal p := by
  apply primeBand_sound audit20809 pr mod (by omega)
  change p/16<20809+96
  omega
end PowerfulEuclid.Cube.Primitive
