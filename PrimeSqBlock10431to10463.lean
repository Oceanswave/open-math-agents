import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values10431 : List ℕ := [47, 83, 3, 5, 199, 3, 41, 2331281479622532, 3, 7, 11, 3, 13, 5, 3, 397, 7, 3, 5, 61, 3, 11, 328361820926698, 3, 409, 13, 3, 1498128035230192, 5, 3, 7, 27314172842715]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit10431 : primeBand 10431 values10431=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom10431 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 166897≤p) (hi : p<167409) : SquareGoal p := by
  apply primeBand_sound audit10431 pr mod (by omega)
  change p/16<10431+32
  omega
end PowerfulEuclid.Cube.Primitive
