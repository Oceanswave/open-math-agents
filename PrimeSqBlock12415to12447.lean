import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values12415 : List ℕ := [4905417302606955, 3, 3102720257101382, 649072044906435, 3, 19, 7, 3, 3376790342137155, 5, 3, 1131559999514824, 7645252658651667, 3, 5, 23, 3, 11, 290215001350141, 3, 7, 520548081394435, 3, 127, 5, 3, 67, 7, 3, 5, 13, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit12415 : primeBand 12415 values12415=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom12415 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 198641≤p) (hi : p<199153) : SquareGoal p := by
  apply primeBand_sound audit12415 pr mod (by omega)
  change p/16<12415+32
  omega
end PowerfulEuclid.Cube.Primitive
