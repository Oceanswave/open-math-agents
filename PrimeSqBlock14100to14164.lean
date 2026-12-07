import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values14100 : List ℕ := [10666953192337081, 7, 3, 29, 5, 3, 624946957550617, 131, 3, 5, 61, 3, 43, 11500549733734314, 3, 7, 67, 3, 8572843369112532, 5, 3, 101, 7, 3, 5, 4068777793172335, 3, 37, 17, 3, 19, 311, 3, 8849901918963253, 5, 3, 7, 11, 3, 5, 6354180267101857, 3, 353, 7, 3, 17, 3761622256462088, 3, 11, 5, 3, 257, 10540617043788610, 3, 5, 23, 3, 7, 359, 3, 71, 13, 3, 2200279023536381]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit14100 : primeBand 14100 values14100=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom14100 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 225601≤p) (hi : p<226625) : SquareGoal p := by
  apply primeBand_sound audit14100 pr mod (by omega)
  change p/16<14100+64
  omega
end PowerfulEuclid.Cube.Primitive
