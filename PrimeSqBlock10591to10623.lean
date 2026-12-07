import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values10591 : List ℕ := [870588548379422, 3, 3952179097229519, 5, 3, 19, 354853580593518, 3, 5, 31, 3, 2355485415374683, 4588361004551073, 3, 1318296220292545, 11, 3, 7, 5, 3, 3919345613725423, 13, 3, 5, 7, 3, 11, 2451981111017751, 3, 367, 4537246713000593, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit10591 : primeBand 10591 values10591=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom10591 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 169457≤p) (hi : p<169969) : SquareGoal p := by
  apply primeBand_sound audit10591 pr mod (by omega)
  change p/16<10591+32
  omega
end PowerfulEuclid.Cube.Primitive
