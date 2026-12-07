import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values12319 : List ℕ := [5, 3, 6401096869641017, 11, 3, 5, 19, 3, 971778488741710, 13, 3, 7, 1242503510113926, 3, 11, 5, 3, 31, 7, 3, 5, 1462490515144837, 3, 59, 17, 3, 1545224622292748, 251, 3, 5400410394415646, 5, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit12319 : primeBand 12319 values12319=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom12319 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 197105≤p) (hi : p<197617) : SquareGoal p := by
  apply primeBand_sound audit12319 pr mod (by omega)
  change p/16<12319+32
  omega
end PowerfulEuclid.Cube.Primitive
