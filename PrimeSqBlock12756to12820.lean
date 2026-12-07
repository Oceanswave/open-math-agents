import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values12756 : List ℕ := [83, 7, 3, 5, 8278584611293441, 3, 11, 53, 3, 167, 157, 3, 17, 5, 3, 7, 526972760300483, 3, 5, 23, 3, 89, 7, 3, 8169717484359307, 19, 3, 13, 5, 3, 149, 109, 3, 5, 1020051941628669, 3, 7, 79, 3, 11, 13, 3, 23, 5, 3, 31, 17, 3, 5, 211, 3, 2434578409159326, 101, 3, 97, 71, 3, 7, 5, 3, 53, 11, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit12756 : primeBand 12756 values12756=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom12756 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 204097≤p) (hi : p<205121) : SquareGoal p := by
  apply primeBand_sound audit12756 pr mod (by omega)
  change p/16<12756+64
  omega
end PowerfulEuclid.Cube.Primitive
