import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values12500 : List ℕ := [3, 2395445058680282, 7606049321179089, 3, 5, 7, 3, 83, 29, 3, 13, 5379144638371484, 3, 17, 5, 3, 5200826681429355, 7985062801290344, 3, 5, 11, 3, 23, 13, 3, 6550802631141299, 7, 3, 41, 5, 3, 11, 1221256793528677, 3, 5, 131, 3, 29, 170891483779808, 3, 7, 1059729437482895, 3, 422958552341090, 5, 3, 47, 7, 3, 5, 113, 3, 229, 11, 3, 316891037594620, 79, 3, 3692791982285994, 5, 3, 7, 13, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit12500 : primeBand 12500 values12500=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom12500 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 200001≤p) (hi : p<201025) : SquareGoal p := by
  apply primeBand_sound audit12500 pr mod (by omega)
  change p/16<12500+64
  omega
end PowerfulEuclid.Cube.Primitive
