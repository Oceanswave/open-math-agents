import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values9727 : List ℕ := [103, 3, 5, 151, 3, 31, 7, 3, 109, 93395611490243, 3, 1196568600965307, 5, 3, 13, 17, 3, 5, 1408124990110080, 3, 7, 11, 3, 73, 89, 3, 29, 5, 3, 139, 107, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit9727 : primeBand 9727 values9727=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom9727 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 155633≤p) (hi : p<156145) : SquareGoal p := by
  apply primeBand_sound audit9727 pr mod (by omega)
  change p/16<9727+32
  omega
end PowerfulEuclid.Cube.Primitive
