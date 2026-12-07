import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values12031 : List ℕ := [6681997513715859, 3, 5475096521432261, 5, 3, 7, 17, 3, 5, 19, 3, 13, 7, 3, 439, 3003257781879127, 3, 43, 5, 3, 5045193624486802, 3123804801047924, 3, 5, 13, 3, 7, 11, 3, 6033385505520786, 2385105363549705, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit12031 : primeBand 12031 values12031=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom12031 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 192497≤p) (hi : p<193009) : SquareGoal p := by
  apply primeBand_sound audit12031 pr mod (by omega)
  change p/16<12031+32
  omega
end PowerfulEuclid.Cube.Primitive
