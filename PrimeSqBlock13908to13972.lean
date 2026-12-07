import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values13908 : List ℕ := [193, 5, 3, 73, 7, 3, 5, 67, 3, 11, 83, 3, 283, 19, 3, 367, 5, 3, 7, 13, 3, 5, 107, 3, 9953411407514654, 7, 3, 59, 3951670986160710, 3, 850277243248881, 5, 3, 17, 37, 3, 5, 347, 3, 7, 23, 3, 11, 253044013435562, 3, 13, 5, 3, 47, 831070386587891, 3, 5, 1195366439438089, 3, 127, 41, 3, 2722821582950895, 13, 3, 7, 5, 3, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit13908 : primeBand 13908 values13908=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom13908 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 222529≤p) (hi : p<223553) : SquareGoal p := by
  apply primeBand_sound audit13908 pr mod (by omega)
  change p/16<13908+64
  omega
end PowerfulEuclid.Cube.Primitive
