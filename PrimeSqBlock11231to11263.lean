import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values11231 : List ℕ := [3, 29, 11, 3, 67, 13, 3, 7, 5, 3, 37, 19, 3, 5, 7, 3, 2026305041791754, 4244378051689041, 3, 4982241537374060, 31, 3, 401, 5, 3, 717920529992554, 23, 3, 5, 1373002204406442, 3, 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit11231 : primeBand 11231 values11231=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom11231 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 179697≤p) (hi : p<180209) : SquareGoal p := by
  apply primeBand_sound audit11231 pr mod (by omega)
  change p/16<11231+32
  omega
end PowerfulEuclid.Cube.Primitive
