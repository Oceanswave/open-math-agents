import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values9599 : List ℕ := [3, 7, 23, 3, 3389554159158466, 5, 3, 17, 7, 3, 5, 179, 3, 113, 37, 3, 2932936781515766, 11, 3, 2809022164186486, 5, 3, 7, 2928678687175375, 3, 5, 114014966505049, 3, 11, 7, 3, 1172231395190967]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit9599 : primeBand 9599 values9599=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom9599 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 153585≤p) (hi : p<154097) : SquareGoal p := by
  apply primeBand_sound audit9599 pr mod (by omega)
  change p/16<9599+32
  omega
end PowerfulEuclid.Cube.Primitive
