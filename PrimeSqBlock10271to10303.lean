import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values10271 : List ℕ := [3, 7, 19, 3, 29, 11, 3, 4236555350964255, 5, 3, 271, 953414154947497, 3, 5, 43, 3, 11, 97, 3, 31, 23, 3, 7, 5, 3, 257, 67, 3, 5, 7, 3, 191]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit10271 : primeBand 10271 values10271=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom10271 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 164337≤p) (hi : p<164849) : SquareGoal p := by
  apply primeBand_sound audit10271 pr mod (by omega)
  change p/16<10271+32
  omega
end PowerfulEuclid.Cube.Primitive
