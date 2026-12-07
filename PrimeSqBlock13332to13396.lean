import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values13332 : List ℕ := [19, 8155348705437570, 3, 5922422443815580, 379, 3, 7, 5, 3, 113, 13, 3, 5, 7, 3, 5598144504409253, 41, 3, 23, 19, 3, 7928428033395518, 5, 3, 11, 6090117004823378, 3, 5, 181, 3, 439, 17, 3, 281, 7, 3, 13, 5, 3, 349, 4839954105603740, 3, 5, 173, 3, 5862784978164805, 11, 3, 7, 13, 3, 8580097158691039, 5, 3, 4190888602556942, 7, 3, 5, 31, 3, 47, 421, 3, 107]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit13332 : primeBand 13332 values13332=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom13332 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 213313≤p) (hi : p<214337) : SquareGoal p := by
  apply primeBand_sound audit13332 pr mod (by omega)
  change p/16<13332+64
  omega
end PowerfulEuclid.Cube.Primitive
