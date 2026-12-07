import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values9567 : List ℕ := [588321145348796, 1994490733948151, 3, 19, 1774213150285385, 3, 89, 5, 3, 37, 31, 3, 5, 1460704182935949, 3, 2632775010292075, 11, 3, 13, 7, 3, 3430853109100870, 5, 3, 511345137976342, 167, 3, 5, 135288336671768, 3, 43, 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit9567 : primeBand 9567 values9567=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom9567 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 153073≤p) (hi : p<153585) : SquareGoal p := by
  apply primeBand_sound audit9567 pr mod (by omega)
  change p/16<9567+32
  omega
end PowerfulEuclid.Cube.Primitive
