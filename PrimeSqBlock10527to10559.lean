import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values10527 : List ℕ := [1626797838258398, 214878125257406, 3, 1656166105923927, 7, 3, 127, 5, 3, 29, 53, 3, 5, 11, 3, 3016325269551702, 43, 3, 7, 1438249648471872, 3, 1301087770373307, 5, 3, 11, 7, 3, 5, 281, 3, 3374715798449271, 17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit10527 : primeBand 10527 values10527=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom10527 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 168433≤p) (hi : p<168945) : SquareGoal p := by
  apply primeBand_sound audit10527 pr mod (by omega)
  change p/16<10527+32
  omega
end PowerfulEuclid.Cube.Primitive
