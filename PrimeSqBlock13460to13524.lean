import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values13460 : List ℕ := [3, 37, 1133259895587202, 3, 5, 17, 3, 43, 229, 3, 4326233836703262, 7, 3, 73, 5, 3, 5507811902634287, 11, 3, 5, 5493591301912193, 3, 17, 31, 3, 7, 47, 3, 11, 5, 3, 2063793287538396, 7, 3, 5, 7289158338584892, 3, 2644842936571697, 13, 3, 61, 337, 3, 19, 5, 3, 7, 6090686464887491, 3, 5, 11, 3, 41, 7, 3, 101, 17, 3, 9416653451675984, 5, 3, 11, 19, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit13460 : primeBand 13460 values13460=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom13460 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 215361≤p) (hi : p<216385) : SquareGoal p := by
  apply primeBand_sound audit13460 pr mod (by omega)
  change p/16<13460+64
  omega
end PowerfulEuclid.Cube.Primitive
