import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values15913 : List ℕ := [17, 3, 149, 13, 3, 43, 5, 3, 7, 8586741548381028, 3, 5, 67, 3, 9190176176904631, 7, 3, 11, 41, 3, 2167776879104078, 5, 3, 3655533619994961, 7209332141454914, 3, 5, 37, 3, 7, 53, 3, 6981153800111488, 4309876565938255, 3, 109, 5, 3, 1256176852477676, 11, 3, 5, 13, 3, 13000483868919283, 11006801000271667, 3, 11209287293957886, 43, 3, 7, 5, 3, 10662005916748387, 12833489022701160, 3, 5, 7, 3, 23, 19, 3, 233, 4376600812742572, 3, 3152722139732348, 5, 3, 13, 9988220291430060, 3, 5, 11, 3, 229, 29, 3, 13012786176283909, 7, 3, 83, 5, 3, 11, 311, 3, 5, 59, 3, 8465365110218321, 2810222146801853, 3, 7, 71, 3, 15850730797416885]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit15913 : primeBand 15913 values15913=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom15913 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 254609≤p) (hi : p<256145) : SquareGoal p := by
  apply primeBand_sound audit15913 pr mod (by omega)
  change p/16<15913+96
  omega
end PowerfulEuclid.Cube.Primitive
