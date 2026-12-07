import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values12351 : List ℕ := [7, 257, 3, 5, 11, 3, 4046105927001216, 7, 3, 17, 23, 3, 19, 5, 3, 11, 13, 3, 5, 5345348929344889, 3, 7, 550789825222861, 3, 389, 7749342779654650, 3, 73, 5, 3, 1970835248280662, 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit12351 : primeBand 12351 values12351=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom12351 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 197617≤p) (hi : p<198129) : SquareGoal p := by
  apply primeBand_sound audit12351 pr mod (by omega)
  change p/16<12351+32
  omega
end PowerfulEuclid.Cube.Primitive
