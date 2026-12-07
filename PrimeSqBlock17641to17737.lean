import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values17641 : List ℕ := [29, 3, 7, 5, 3, 11, 17, 3, 5, 7, 3, 59, 41, 3, 1259073457414718, 101, 3, 13, 5, 3, 13678252691567866, 461, 3, 5, 179, 3, 67, 11, 3, 29, 7, 3, 6087350034759932, 5, 3, 277, 7215924718588557, 3, 5, 22577393003526693, 3, 9993774604801784, 19, 3, 7, 9522114464138642, 3, 22536575570565622, 5, 3, 79, 7, 3, 5, 15003714140202087, 3, 13, 17, 3, 173, 11, 3, 149, 5, 3, 7, 73, 3, 5, 13, 3, 11, 7, 3, 17, 37, 3, 16373958139321378, 5, 3, 19, 9966206417552190, 3, 5, 15996101789605980, 3, 7, 29, 3, 31, 20761651340855015, 3, 151, 5, 3, 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit17641 : primeBand 17641 values17641=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom17641 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 282257≤p) (hi : p<283793) : SquareGoal p := by
  apply primeBand_sound audit17641 pr mod (by omega)
  change p/16<17641+96
  omega
end PowerfulEuclid.Cube.Primitive
