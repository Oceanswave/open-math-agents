import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values13268 : List ℕ := [3, 5, 241, 3, 9063453446513917, 3701459493869125, 3, 7, 37, 3, 17, 5, 3, 23, 7, 3, 5, 3790904121057557, 3, 1004239594957321, 107, 3, 11, 29, 3, 53, 5, 3, 7, 31, 3, 5, 9464050682630779, 3, 331, 7, 3, 8079260006579689, 7421892108879952, 3, 71, 5, 3, 89, 11, 3, 5, 163, 3, 7, 409, 3, 29, 131, 3, 11, 5, 3, 13409872470725, 23, 3, 5, 3369550470685970, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit13268 : primeBand 13268 values13268=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom13268 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 212289≤p) (hi : p<213313) : SquareGoal p := by
  apply primeBand_sound audit13268 pr mod (by omega)
  change p/16<13268+64
  omega
end PowerfulEuclid.Cube.Primitive
