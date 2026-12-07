import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values10367 : List ℕ := [3, 19, 5, 3, 17, 263, 3, 5, 11, 3, 7, 13, 3, 3415923502813371, 163, 3, 23, 5, 3, 11, 19, 3, 5, 37, 3, 4570375900933617, 4090007900533015, 3, 59, 41, 3, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit10367 : primeBand 10367 values10367=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom10367 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 165873≤p) (hi : p<166385) : SquareGoal p := by
  apply primeBand_sound audit10367 pr mod (by omega)
  change p/16<10367+32
  omega
end PowerfulEuclid.Cube.Primitive
