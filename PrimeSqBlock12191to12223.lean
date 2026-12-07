import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values12191 : List ℕ := [3, 19, 1142752862271691, 3, 3138125837977779, 6047751161084196, 3, 13, 5, 3, 11, 101, 3, 5, 1809851730217505, 3, 17, 7415604005034892, 3, 347, 7, 3, 263, 5, 3, 3251203052402802, 47, 3, 5, 43, 3, 283]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit12191 : primeBand 12191 values12191=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom12191 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 195057≤p) (hi : p<195569) : SquareGoal p := by
  apply primeBand_sound audit12191 pr mod (by omega)
  change p/16<12191+32
  omega
end PowerfulEuclid.Cube.Primitive
