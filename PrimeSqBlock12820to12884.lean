import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values12820 : List ℕ := [7, 3, 13, 199, 3, 6013722511984702, 163, 3, 11, 5, 3, 2727511291228115, 31, 3, 5, 13, 3, 293, 19, 3, 5186873780717947, 7, 3, 67, 5, 3, 1718259192284960, 4977564699110239, 3, 5, 11, 3, 4290166784779875, 17, 3, 7, 29, 3, 419, 5, 3, 11, 7, 3, 5, 43, 3, 23, 227, 3, 17, 8541306909359119, 3, 59, 5, 3, 7, 8176473085831479, 3, 5, 2447962452091991, 3, 71, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit12820 : primeBand 12820 values12820=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom12820 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 205121≤p) (hi : p<206145) : SquareGoal p := by
  apply primeBand_sound audit12820 pr mod (by omega)
  change p/16<12820+64
  omega
end PowerfulEuclid.Cube.Primitive
