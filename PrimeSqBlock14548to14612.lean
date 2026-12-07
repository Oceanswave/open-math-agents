import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values14548 : List ℕ := [19, 3, 2536993475755072, 13, 3, 17, 5, 3, 7, 89, 3, 5, 8045902265322090, 3, 151, 7, 3, 53, 11, 3, 31, 5, 3, 37, 107, 3, 5, 6097939983446785, 3, 7, 41, 3, 263, 5343254007942812, 3, 6233255167805211, 5, 3, 19, 17, 3, 5, 13, 3, 23, 10533821514248178, 3, 293, 29, 3, 7, 5, 3, 8580888888864959, 167, 3, 5, 7, 3, 12637144031920581, 37, 3, 11, 6124634799394030]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit14548 : primeBand 14548 values14548=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom14548 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 232769≤p) (hi : p<233793) : SquareGoal p := by
  apply primeBand_sound audit14548 pr mod (by omega)
  change p/16<14548+64
  omega
end PowerfulEuclid.Cube.Primitive
