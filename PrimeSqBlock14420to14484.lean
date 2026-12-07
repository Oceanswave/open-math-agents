import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values14420 : List ℕ := [3, 13, 29, 3, 5, 149, 3, 1837540421827280, 8879699710121887, 3, 7, 23, 3, 6777463168880364, 5, 3, 2802673805927238, 7, 3, 5, 7423950588445127, 3, 311, 179, 3, 11, 181, 3, 6187157099835324, 5, 3, 7, 79, 3, 5, 41, 3, 227, 7, 3, 13, 401, 3, 9749932857705721, 5, 3, 59, 11, 3, 5, 127, 3, 7, 13, 3, 31, 61, 3, 11, 5, 3, 223, 139, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit14420 : primeBand 14420 values14420=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom14420 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 230721≤p) (hi : p<231745) : SquareGoal p := by
  apply primeBand_sound audit14420 pr mod (by omega)
  change p/16<14420+64
  omega
end PowerfulEuclid.Cube.Primitive
