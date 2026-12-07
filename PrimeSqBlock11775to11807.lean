import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values11775 : List ℕ := [3988658216821721, 6203202043165112, 3, 31, 5, 3, 233, 13, 3, 5, 193, 3, 103, 4100990593340165, 3, 41, 7, 3, 19, 5, 3, 37, 1185034780992796, 3, 5, 6260547496864420, 3, 1152231965900047, 127, 3, 7, 109]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit11775 : primeBand 11775 values11775=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom11775 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 188401≤p) (hi : p<188913) : SquareGoal p := by
  apply primeBand_sound audit11775 pr mod (by omega)
  change p/16<11775+32
  omega
end PowerfulEuclid.Cube.Primitive
