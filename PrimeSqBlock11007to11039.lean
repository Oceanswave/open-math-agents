import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values11007 : List ℕ := [7, 2804083407758057, 3, 1654661658117109, 41, 3, 11, 5, 3, 43, 17, 3, 5, 2676885686087870, 3, 913051307321369, 4055475932783991, 3, 39862381746183, 1810102410535711, 3, 7, 5, 3, 5178043280824422, 199, 3, 5, 7, 3, 137, 5061898264031990]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit11007 : primeBand 11007 values11007=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom11007 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 176113≤p) (hi : p<176625) : SquareGoal p := by
  apply primeBand_sound audit11007 pr mod (by omega)
  change p/16<11007+32
  omega
end PowerfulEuclid.Cube.Primitive
