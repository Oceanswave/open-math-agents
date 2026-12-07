import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values12223 : List ℕ := [11, 3, 7, 199, 3, 97, 5, 3, 6383352991187952, 7, 3, 5, 3582948360996208, 3, 13, 5806387364608909, 3, 37, 17, 3, 31, 5, 3, 7, 29, 3, 5, 13, 3, 3490913105671197, 7, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit12223 : primeBand 12223 values12223=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom12223 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 195569≤p) (hi : p<196081) : SquareGoal p := by
  apply primeBand_sound audit12223 pr mod (by omega)
  change p/16<12223+32
  omega
end PowerfulEuclid.Cube.Primitive
