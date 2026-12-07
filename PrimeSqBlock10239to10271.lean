import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values10239 : List ℕ := [5, 228152688750757, 3, 37, 11, 3, 23, 29, 3, 13, 5, 3, 7, 17, 3, 5, 71, 3, 2863729856940410, 7, 3, 167, 13, 3, 2429822415398041, 5, 3, 83, 61, 3, 5, 3245201581094303]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit10239 : primeBand 10239 values10239=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom10239 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 163825≤p) (hi : p<164337) : SquareGoal p := by
  apply primeBand_sound audit10239 pr mod (by omega)
  change p/16<10239+32
  omega
end PowerfulEuclid.Cube.Primitive
