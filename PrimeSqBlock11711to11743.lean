import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values11711 : List ℕ := [3, 4504916272150790, 3872667395963814, 3, 2095537289049266, 31, 3, 433, 5, 3, 7, 37, 3, 5, 29, 3, 4215812454762959, 7, 3, 13, 17, 3, 227, 5, 3, 19, 5183236097192356, 3, 5, 23, 3, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit11711 : primeBand 11711 values11711=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom11711 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 187377≤p) (hi : p<187889) : SquareGoal p := by
  apply primeBand_sound audit11711 pr mod (by omega)
  change p/16<11711+32
  omega
end PowerfulEuclid.Cube.Primitive
