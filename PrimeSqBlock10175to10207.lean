import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values10175 : List ℕ := [3, 23, 11, 3, 5, 2673719585106, 3, 101, 13, 3, 107, 79, 3, 7, 5, 3, 41, 313, 3, 5, 7, 3, 19, 3280520279412766, 3, 293, 17, 3, 3401364264736226, 5, 3, 61]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit10175 : primeBand 10175 values10175=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom10175 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 162801≤p) (hi : p<163313) : SquareGoal p := by
  apply primeBand_sound audit10175 pr mod (by omega)
  change p/16<10175+32
  omega
end PowerfulEuclid.Cube.Primitive
