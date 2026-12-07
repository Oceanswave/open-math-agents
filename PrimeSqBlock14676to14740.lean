import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values14676 : List ℕ := [11, 3560894515870219, 3, 5, 193, 3, 7, 29, 3, 12009346348864392, 6000154024151202, 3, 4678018321247293, 5, 3, 11652865822717291, 31, 3, 5, 191, 3, 113, 11, 3, 19, 41, 3, 7, 5, 3, 17, 13, 3, 5, 7, 3, 29, 151, 3, 10872627327979398, 241, 3, 11096204819936178, 5, 3, 7972282628493638, 10715796411329139, 3, 5, 5965141198888053, 3, 101, 71, 3, 23, 7, 3, 13, 5, 3, 137, 1766639203817124, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit14676 : primeBand 14676 values14676=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom14676 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 234817≤p) (hi : p<235841) : SquareGoal p := by
  apply primeBand_sound audit14676 pr mod (by omega)
  change p/16<14676+64
  omega
end PowerfulEuclid.Cube.Primitive
