import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values11103 : List ℕ := [59, 5, 3, 13, 71, 3, 5, 717642060523906, 3, 7, 269, 3, 3589026318297520, 29, 3, 1543547959057100, 5, 3, 61, 2884530480531094, 3, 5, 5533720152913450, 3, 31, 19, 3, 37, 313, 3, 7, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit11103 : primeBand 11103 values11103=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom11103 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 177649≤p) (hi : p<178161) : SquareGoal p := by
  apply primeBand_sound audit11103 pr mod (by omega)
  change p/16<11103+32
  omega
end PowerfulEuclid.Cube.Primitive
