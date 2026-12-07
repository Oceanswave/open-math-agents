import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values10847 : List ℕ := [3, 11, 5, 3, 784264863061190, 401, 3, 5, 29, 3, 3967142387706983, 4305935944142647, 3, 7, 408527148544662, 3, 179, 5, 3, 23, 7, 3, 5, 11, 3, 13, 3887415763774212, 3, 191, 216905903479074, 3, 827015945838]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit10847 : primeBand 10847 values10847=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom10847 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 173553≤p) (hi : p<174065) : SquareGoal p := by
  apply primeBand_sound audit10847 pr mod (by omega)
  change p/16<10847+32
  omega
end PowerfulEuclid.Cube.Primitive
