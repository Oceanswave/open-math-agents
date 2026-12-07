import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values11551 : List ℕ := [29, 3, 7, 5, 3, 23, 5036525881012056, 3, 5, 7, 3, 5075264651190550, 11, 3, 19, 3806439229702695, 3, 1190305044250617, 5, 3, 3066986300128959, 4282851521617565, 3, 5, 43, 3, 5392483081913384, 17, 3, 29, 7, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit11551 : primeBand 11551 values11551=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom11551 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 184817≤p) (hi : p<185329) : SquareGoal p := by
  apply primeBand_sound audit11551 pr mod (by omega)
  change p/16<11551+32
  omega
end PowerfulEuclid.Cube.Primitive
