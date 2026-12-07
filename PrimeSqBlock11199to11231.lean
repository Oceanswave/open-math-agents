import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values11199 : List ℕ := [5, 11, 3, 419331440295327, 7, 3, 3758917136374217, 193, 3, 389, 5, 3, 11, 3588458655023512, 3, 5, 1667306754831677, 3, 7, 239, 3, 31, 17, 3, 13, 5, 3, 53, 4330615827895061, 3, 5, 47]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit11199 : primeBand 11199 values11199=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom11199 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 179185≤p) (hi : p<179697) : SquareGoal p := by
  apply primeBand_sound audit11199 pr mod (by omega)
  change p/16<11199+32
  omega
end PowerfulEuclid.Cube.Primitive
