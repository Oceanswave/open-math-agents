import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values12095 : List ℕ := [3, 103, 19, 3, 5, 5232711003615538, 3, 11, 1355097704701483, 3, 17, 7, 3, 23, 5, 3, 107, 5466472643375556, 3, 5, 4241563200043913, 3, 784387746804146, 41, 3, 7, 292124432448654, 3, 47, 5, 3, 4347262375637455]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit12095 : primeBand 12095 values12095=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom12095 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 193521≤p) (hi : p<194033) : SquareGoal p := by
  apply primeBand_sound audit12095 pr mod (by omega)
  change p/16<12095+32
  omega
end PowerfulEuclid.Cube.Primitive
