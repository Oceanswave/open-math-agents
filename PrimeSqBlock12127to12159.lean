import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values12127 : List ℕ := [7, 3, 5, 421, 3, 2959817483432405, 13, 3, 11, 277, 3, 157, 5, 3, 7, 131, 3, 5, 317, 3, 1361225434827770, 7, 3, 31, 433, 3, 337, 5, 3, 17, 11, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit12127 : primeBand 12127 values12127=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom12127 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 194033≤p) (hi : p<194545) : SquareGoal p := by
  apply primeBand_sound audit12127 pr mod (by omega)
  change p/16<12127+32
  omega
end PowerfulEuclid.Cube.Primitive
