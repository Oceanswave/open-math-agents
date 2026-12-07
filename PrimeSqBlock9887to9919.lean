import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values9887 : List ℕ := [3, 3282354703736361, 5, 3, 11, 163, 3, 5, 17, 3, 13, 29, 3, 23, 7, 3, 810362832880722, 5, 3, 353, 293, 3, 5, 13, 3, 17, 11, 3, 7, 2187214652434383, 3, 31]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit9887 : primeBand 9887 values9887=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom9887 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 158193≤p) (hi : p<158705) : SquareGoal p := by
  apply primeBand_sound audit9887 pr mod (by omega)
  change p/16<9887+32
  omega
end PowerfulEuclid.Cube.Primitive
