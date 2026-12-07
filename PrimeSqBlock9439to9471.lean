import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values9439 : List ℕ := [5, 3, 340331527709184, 13, 3, 5, 3223926175580112, 3, 870583734789417, 635277077531304, 3, 525704752301886, 11, 3, 7, 5, 3, 19, 337, 3, 5, 7, 3, 11, 23, 3, 37, 311, 3, 13, 5, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit9439 : primeBand 9439 values9439=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom9439 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 151025≤p) (hi : p<151537) : SquareGoal p := by
  apply primeBand_sound audit9439 pr mod (by omega)
  change p/16<9439+32
  omega
end PowerfulEuclid.Cube.Primitive
