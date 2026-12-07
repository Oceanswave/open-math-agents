import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values11263 : List ℕ := [307, 3, 4438444515112528, 7, 3, 3436987122604819, 5, 3, 3368237995821965, 17, 3, 5, 13, 3, 11, 37, 3, 7, 2304315624042317, 3, 73, 5, 3, 359, 7, 3, 5, 29, 3, 79, 101, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit11263 : primeBand 11263 values11263=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom11263 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 180209≤p) (hi : p<180721) : SquareGoal p := by
  apply primeBand_sound audit11263 pr mod (by omega)
  change p/16<11263+32
  omega
end PowerfulEuclid.Cube.Primitive
