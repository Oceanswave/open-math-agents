import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values15380 : List ℕ := [3, 5187330556420874, 7, 3, 5, 37, 3, 14660676923620592, 2762300051473919, 3, 14647719949148677, 11, 3, 8545007549587112, 5, 3, 7, 23, 3, 5, 79, 3, 11, 7, 3, 31, 6337512090385934, 3, 29, 5, 3, 3864574971050781, 83, 3, 5, 9861210786637236, 3, 7, 11697638136723863, 3, 17, 137, 3, 5593724369379337, 5, 3, 10109759477188539, 14691036329543350, 3, 5, 271, 3, 1505677327817872, 509169486697402, 3, 11, 31, 3, 7, 5, 3, 19, 2379480786866726, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit15380 : primeBand 15380 values15380=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom15380 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 246081≤p) (hi : p<247105) : SquareGoal p := by
  apply primeBand_sound audit15380 pr mod (by omega)
  change p/16<15380+64
  omega
end PowerfulEuclid.Cube.Primitive
