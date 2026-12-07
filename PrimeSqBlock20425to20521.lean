import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values20425 : List ℕ := [29, 3, 13, 461, 3, 11706002308768767, 89, 3, 43, 5, 3, 7, 29621650781326287, 3, 5, 11, 3, 47, 7, 3, 373, 277, 3, 53, 5, 3, 11, 17, 3, 5, 293, 3, 7, 31, 3, 113, 443, 3, 34182439167127831, 5, 3, 13, 3806493195119605, 3, 5, 193, 3, 28418524650503734, 11, 3, 83, 19, 3, 7, 5, 3, 67, 41, 3, 5, 7, 3, 163, 24332224672902916, 3, 137, 37, 3, 26982249858760148, 5, 3, 353, 14013071432596084, 3, 5, 241, 3, 223, 17, 3, 13, 7, 3, 14892507288643649, 5, 3, 23155848060263152, 29, 3, 5, 61, 3, 11, 13, 3, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit20425 : primeBand 20425 values20425=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom20425 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 326801≤p) (hi : p<328337) : SquareGoal p := by
  apply primeBand_sound audit20425 pr mod (by omega)
  change p/16<20425+96
  omega
end PowerfulEuclid.Cube.Primitive
