import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values16489 : List ℕ := [5, 3, 11, 367, 3, 5, 7, 3, 3765492864995062, 107, 3, 227, 13, 3, 71, 5, 3, 79, 8672394516265842, 3, 5, 29, 3, 349, 11, 3, 89, 7, 3, 13145773772838229, 5, 3, 31, 549458409458538, 3, 5, 17, 3, 13, 67, 3, 7, 59, 3, 893840456654807, 5, 3, 4830415959359653, 7, 3, 5, 13, 3, 17, 19, 3, 101, 11, 3, 9789111111991537, 5, 3, 7, 31, 3, 5, 12746973717323133, 3, 11, 7, 3, 4519786352066665, 4502973840172830, 3, 43, 5, 3, 13, 139, 3, 5, 23, 3, 7, 2227909450673899, 3, 163, 17, 3, 10375222617815395, 5, 3, 19, 12083698180785733, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit16489 : primeBand 16489 values16489=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom16489 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 263825≤p) (hi : p<265361) : SquareGoal p := by
  apply primeBand_sound audit16489 pr mod (by omega)
  change p/16<16489+96
  omega
end PowerfulEuclid.Cube.Primitive
