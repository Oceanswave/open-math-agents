import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values13780 : List ℕ := [97, 3, 5540814320667418, 161813608887288, 3, 11, 7, 3, 17, 5, 3, 263, 3497725018387212, 3, 5, 6514371755828966, 3, 13, 277, 3, 7, 439, 3, 269, 5, 3, 6614774450239681, 7, 3, 5, 13, 3, 223, 29, 3, 47, 443, 3, 11, 5, 3, 7, 17, 3, 5, 2607051127494483, 3, 5690066640175897, 7, 3, 1897414915176061, 37, 3, 23, 5, 3, 13, 10435005453837161, 3, 5, 11, 3, 7, 1995341081396882]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit13780 : primeBand 13780 values13780=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom13780 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 220481≤p) (hi : p<221505) : SquareGoal p := by
  apply primeBand_sound audit13780 pr mod (by omega)
  change p/16<13780+64
  omega
end PowerfulEuclid.Cube.Primitive
