import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values20905 : List ℕ := [7, 3, 12182680124299300, 13, 3, 24786512591104087, 17, 3, 11, 5, 3, 379, 23, 3, 5, 6325500931373929, 3, 6274123423136650, 31, 3, 53, 7, 3, 17, 5, 3, 11408445799114410, 19, 3, 5, 11, 3, 11797901235472201, 19135482226872295, 3, 7, 25224690047419991, 3, 25794989253596148, 5, 3, 11, 7, 3, 5, 67, 3, 281, 2444280510875805, 3, 30283530036858383, 59, 3, 97, 5, 3, 7, 17, 3, 5, 89, 3, 1905806058849590, 7, 3, 19, 421, 3, 13, 5, 3, 29, 22254326818188583, 3, 5, 19389559477344988, 3, 7, 32013620198527153, 3, 31, 13, 3, 12772434157686889, 5, 3, 20955749771160500, 43, 3, 5, 283, 3, 6796851658384748, 191, 3, 277]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit20905 : primeBand 20905 values20905=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom20905 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 334481≤p) (hi : p<336017) : SquareGoal p := by
  apply primeBand_sound audit20905 pr mod (by omega)
  change p/16<20905+96
  omega
end PowerfulEuclid.Cube.Primitive
