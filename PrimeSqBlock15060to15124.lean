import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values15060 : List ℕ := [7, 11, 3, 17, 5, 3, 193, 7, 3, 5, 41, 3, 11, 4013503101956905, 3, 23, 109, 3, 5428646883014949, 5, 3, 7, 5485434595625233, 3, 5, 5276876722950354, 3, 13624238919967115, 7, 3, 13929789876845964, 89, 3, 6642234732025951, 5, 3, 3911498582407387, 13, 3, 5, 1748495050036977, 3, 7, 167, 3, 11, 263, 3, 163, 5, 3, 41, 12153210041474197, 3, 5, 59, 3, 11453634043831975, 19, 3, 9378078113763112, 23, 3, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit15060 : primeBand 15060 values15060=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom15060 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 240961≤p) (hi : p<241985) : SquareGoal p := by
  apply primeBand_sound audit15060 pr mod (by omega)
  change p/16<15060+64
  omega
end PowerfulEuclid.Cube.Primitive
