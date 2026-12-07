import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values12948 : List ℕ := [4582208369205021, 5, 3, 43, 13, 3, 5, 17, 3, 379, 8330147841640707, 3, 7, 2746413455800771, 3, 7427029687600439, 5, 3, 2080893419867188, 7, 3, 5, 8923798474731630, 3, 17, 4060629112629489, 3, 53, 191, 3, 13, 5, 3, 7, 11, 3, 5, 373, 3, 31, 7, 3, 19, 13, 3, 11, 5, 3, 269, 6433419971013645, 3, 5, 8342526431411935, 3, 7, 7520908862318675, 3, 23, 17, 3, 292647162503728, 5, 3, 179]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit12948 : primeBand 12948 values12948=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom12948 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 207169≤p) (hi : p<208193) : SquareGoal p := by
  apply primeBand_sound audit12948 pr mod (by omega)
  change p/16<12948+64
  omega
end PowerfulEuclid.Cube.Primitive
