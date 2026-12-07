import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values17065 : List ℕ := [137, 3, 12646095046169695, 347, 3, 113, 71, 3, 13, 5, 3, 7, 10687562518222174, 3, 5, 6217863996725167, 3, 16983686488538407, 7, 3, 11, 13, 3, 373, 5, 3, 19783589322198033, 9791095828797564, 3, 5, 4129982652066059, 3, 7, 3353543996878569, 3, 13308358908937680, 8814504794037684, 3, 17, 5, 3, 6413174953346843, 11, 3, 5, 31, 3, 13, 19, 3, 251, 18594090391942962, 3, 7, 5, 3, 59, 23, 3, 5, 7, 3, 19711114427301082, 179, 3, 11587768685881547, 67, 3, 467, 5, 3, 10977940326377744, 17, 3, 5, 11, 3, 71, 103, 3, 23, 7, 3, 29, 5, 3, 11, 47, 3, 5, 83, 3, 223, 17327311386418356, 3, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit17065 : primeBand 17065 values17065=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom17065 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 273041≤p) (hi : p<274577) : SquareGoal p := by
  apply primeBand_sound audit17065 pr mod (by omega)
  change p/16<17065+96
  omega
end PowerfulEuclid.Cube.Primitive
