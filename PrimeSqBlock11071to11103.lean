import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values11071 : List ℕ := [19, 3, 23, 5, 3, 4299936544035999, 7, 3, 5, 13, 3, 233, 383, 3, 17, 89, 3, 2772949492490194, 5, 3, 7, 4039294487688812, 3, 5, 167, 3, 4009712502616318, 7, 3, 2677329281650542, 11, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit11071 : primeBand 11071 values11071=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom11071 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 177137≤p) (hi : p<177649) : SquareGoal p := by
  apply primeBand_sound audit11071 pr mod (by omega)
  change p/16<11071+32
  omega
end PowerfulEuclid.Cube.Primitive
