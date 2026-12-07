import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values9535 : List ℕ := [41, 3, 7, 17, 3, 443415564947235, 1629752702150416, 3, 107, 5, 3, 13, 2743719557079134, 3, 5, 11, 3, 2834702704035049, 353, 3, 17, 1038115447478953, 3, 7, 5, 3, 11, 1627264516724922, 3, 5, 7, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit9535 : primeBand 9535 values9535=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom9535 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 152561≤p) (hi : p<153073) : SquareGoal p := by
  apply primeBand_sound audit9535 pr mod (by omega)
  change p/16<9535+32
  omega
end PowerfulEuclid.Cube.Primitive
