import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values10911 : List ℕ := [13, 23, 3, 5, 17, 3, 4272380429723010, 73, 3, 4724538249968151, 3941828004456818, 3, 7, 5, 3, 59, 359, 3, 5, 7, 3, 17, 1838116871636939, 3, 23, 11, 3, 19, 5, 3, 31, 29]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit10911 : primeBand 10911 values10911=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom10911 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 174577≤p) (hi : p<175089) : SquareGoal p := by
  apply primeBand_sound audit10911 pr mod (by omega)
  change p/16<10911+32
  omega
end PowerfulEuclid.Cube.Primitive
