import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values10015 : List ℕ := [23, 3, 83, 89, 3, 7, 223, 3, 11, 5, 3, 19, 7, 3, 5, 3867135255533928, 3, 151, 229, 3, 307, 103, 3, 23, 5, 3, 7, 31, 3, 5, 11, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit10015 : primeBand 10015 values10015=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom10015 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 160241≤p) (hi : p<160753) : SquareGoal p := by
  apply primeBand_sound audit10015 pr mod (by omega)
  change p/16<10015+32
  omega
end PowerfulEuclid.Cube.Primitive
