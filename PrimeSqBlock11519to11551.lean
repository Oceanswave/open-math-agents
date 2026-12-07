import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values11519 : List ℕ := [3, 4550411907909579, 5437886920066925, 3, 2249527407062606, 5, 3, 1920912315572796, 17, 3, 5, 11, 3, 7, 23, 3, 13, 5239372814827893, 3, 3582628429206024, 5, 3, 11, 151, 3, 5, 938327862807037, 3, 2979045039588675, 13, 3, 181]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit11519 : primeBand 11519 values11519=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom11519 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 184305≤p) (hi : p<184817) : SquareGoal p := by
  apply primeBand_sound audit11519 pr mod (by omega)
  change p/16<11519+32
  omega
end PowerfulEuclid.Cube.Primitive
