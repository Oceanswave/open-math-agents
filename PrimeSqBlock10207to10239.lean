import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values10207 : List ℕ := [197, 3, 5, 11, 3, 446109521270996, 530798506983892, 3, 137, 7, 3, 17, 5, 3, 11, 13, 3, 5, 1667187289157321, 3, 2427389597605210, 31, 3, 7, 3898773880830294, 3, 3081488836930212, 5, 3, 199, 7, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit10207 : primeBand 10207 values10207=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom10207 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 163313≤p) (hi : p<163825) : SquareGoal p := by
  apply primeBand_sound audit10207 pr mod (by omega)
  change p/16<10207+32
  omega
end PowerfulEuclid.Cube.Primitive
