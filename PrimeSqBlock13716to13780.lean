import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values13716 : List ℕ := [7, 41, 3, 5, 17, 3, 181, 7, 3, 43, 29, 3, 9339474343018247, 5, 3, 19, 13, 3, 5, 7682754882104272, 3, 7, 3245021663378408, 3, 191, 11, 3, 7829460346695129, 5, 3, 7384217766328379, 845465171048801, 3, 5, 19, 3, 11, 197, 3, 29, 89, 3, 7, 5, 3, 10191048093572521, 31, 3, 5, 7, 3, 167, 43, 3, 53, 13, 3, 4766055165520832, 5, 3, 227, 137, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit13716 : primeBand 13716 values13716=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom13716 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 219457≤p) (hi : p<220481) : SquareGoal p := by
  apply primeBand_sound audit13716 pr mod (by omega)
  change p/16<13716+64
  omega
end PowerfulEuclid.Cube.Primitive
