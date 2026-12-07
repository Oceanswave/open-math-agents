import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values11743 : List ℕ := [13, 3, 6360372923912388, 71, 3, 17, 5, 3, 4129453954151444, 59, 3, 5, 19, 3, 313, 179, 3, 83, 11, 3, 7, 5, 3, 79, 4980070087096595, 3, 5, 7, 3, 11, 1361780894221932, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit11743 : primeBand 11743 values11743=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom11743 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 187889≤p) (hi : p<188401) : SquareGoal p := by
  apply primeBand_sound audit11743 pr mod (by omega)
  change p/16<11743+32
  omega
end PowerfulEuclid.Cube.Primitive
