import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values9855 : List ℕ := [19, 31, 3, 11, 5, 3, 17, 1572183144154578, 3, 5, 2042060517160972, 3, 47, 2687626766195228, 3, 79, 13, 3, 7, 5, 3, 3201264996079343, 23, 3, 5, 7, 3, 1587972065922573, 1880642541117927, 3, 1481197432782058, 367]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit9855 : primeBand 9855 values9855=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom9855 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 157681≤p) (hi : p<158193) : SquareGoal p := by
  apply primeBand_sound audit9855 pr mod (by omega)
  change p/16<9855+32
  omega
end PowerfulEuclid.Cube.Primitive
