import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values16201 : List ℕ := [7, 3, 131, 5, 3, 199, 257, 3, 5, 419, 3, 47, 149, 3, 7, 11, 3, 41, 5, 3, 16584197530212108, 7, 3, 5, 23, 3, 11, 13, 3, 16107744271413717, 16236154387267520, 3, 179, 5, 3, 7, 239, 3, 5, 14491583036527021, 3, 31, 7, 3, 61, 6421387518876971, 3, 23, 5, 3, 16977245487918647, 457, 3, 5, 11499124946743077, 3, 7, 19, 3, 11, 53, 3, 4450725071361863, 5, 3, 317, 13, 3, 5, 17, 3, 167, 31, 3, 109, 8587554097142581, 3, 7, 5, 3, 331, 11, 3, 5, 7, 3, 17, 1780659936294392, 3, 71, 277, 3, 11, 5, 3, 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit16201 : primeBand 16201 values16201=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom16201 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 259217≤p) (hi : p<260753) : SquareGoal p := by
  apply primeBand_sound audit16201 pr mod (by omega)
  change p/16<16201+96
  omega
end PowerfulEuclid.Cube.Primitive
