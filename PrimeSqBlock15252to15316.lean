import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values15252 : List ℕ := [7714302834727895, 13, 3, 67, 7, 3, 1812229666747480, 5, 3, 3408224177139117, 113, 3, 5, 467, 3, 17, 191, 3, 7, 163, 3, 43, 5, 3, 233, 7, 3, 5, 13644473863582213, 3, 23, 11104475569661049, 3, 10955717754143937, 131, 3, 331, 5, 3, 7, 11, 3, 5, 13020450310479142, 3, 13617228278545431, 7, 3, 229, 17, 3, 11, 5, 3, 8295210028322857, 53, 3, 5, 487, 3, 7, 491, 3, 317]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit15252 : primeBand 15252 values15252=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom15252 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 244033≤p) (hi : p<245057) : SquareGoal p := by
  apply primeBand_sound audit15252 pr mod (by omega)
  change p/16<15252+64
  omega
end PowerfulEuclid.Cube.Primitive
