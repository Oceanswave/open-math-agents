import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values14484 : List ℕ := [5, 17, 3, 193, 3216310244573086, 3, 8112224550395195, 19, 3, 7, 5, 3, 41, 37, 3, 5, 7, 3, 17, 10306718626714488, 3, 10952147158310268, 31, 3, 1521864498145224, 5, 3, 11, 13, 3, 5, 71, 3, 359, 67, 3, 47, 7, 3, 23, 5, 3, 12400256850733354, 2930518352483526, 3, 5, 383, 3, 11466321242484683, 11, 3, 7, 17, 3, 13, 5, 3, 197, 7, 3, 5, 409, 3, 746048111774319]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit14484 : primeBand 14484 values14484=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom14484 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 231745≤p) (hi : p<232769) : SquareGoal p := by
  apply primeBand_sound audit14484 pr mod (by omega)
  change p/16<14484+64
  omega
end PowerfulEuclid.Cube.Primitive
