import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values14740 : List ℕ := [17, 3, 11, 33876904934477, 3, 7, 13, 3, 83, 5, 3, 1491956895929287, 7, 3, 5, 47, 3, 17, 5288404534069165, 3, 139, 59, 3, 12081451413560516, 5, 3, 7, 349, 3, 5, 29, 3, 13, 7, 3, 11, 19, 3, 10264437902794452, 5, 3, 61, 163, 3, 5, 13, 3, 7, 6285687231875920, 3, 4922465438391624, 17, 3, 37, 5, 3, 5808741478367012, 11, 3, 5, 43, 3, 47, 239]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit14740 : primeBand 14740 values14740=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom14740 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 235841≤p) (hi : p<236865) : SquareGoal p := by
  apply primeBand_sound audit14740 pr mod (by omega)
  change p/16<14740+64
  omega
end PowerfulEuclid.Cube.Primitive
