import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values16105 : List ℕ := [167, 3, 16017809234774085, 97, 3, 7, 13, 3, 103, 5, 3, 9704039274033747, 7, 3, 5, 14774684966591708, 3, 1268636232904975, 61, 3, 19, 67, 3, 11, 5, 3, 7, 17109346589746652, 3, 5, 13936581275754135, 3, 13, 7, 3, 17104772838748816, 101, 3, 173, 5, 3, 16365248644565452, 15957891232298085, 3, 5, 11, 3, 7, 14436079803274918, 3, 53, 23, 3, 263, 5, 3, 11, 29, 3, 5, 47, 3, 4901354379258649, 17, 3, 1539856645144638, 2225921551368809, 3, 7, 5, 3, 13, 41, 3, 5, 7, 3, 19, 11, 3, 17, 1522730623264176, 3, 7807770133356385, 5, 3, 29, 449, 3, 5, 4217176116084378, 3, 337, 3785773585440580, 3, 4280307302557464]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit16105 : primeBand 16105 values16105=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom16105 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 257681≤p) (hi : p<259217) : SquareGoal p := by
  apply primeBand_sound audit16105 pr mod (by omega)
  change p/16<16105+96
  omega
end PowerfulEuclid.Cube.Primitive
