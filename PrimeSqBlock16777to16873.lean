import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values16777 : List ℕ := [11, 3, 5, 17, 3, 7, 3947242694476017, 3, 271, 491, 3, 11, 5, 3, 37, 41, 3, 5, 13167360948967453, 3, 17, 397, 3, 13, 17538253145500062, 3, 7, 5, 3, 5934367922652338, 11390447802941558, 3, 5, 7, 3, 2808799122925132, 13, 3, 3170930640063516, 10554975106802636, 3, 939411236308725, 5, 3, 11, 79, 3, 5, 17333256221886689, 3, 151, 19, 3, 11689636518757655, 7, 3, 41, 5, 3, 10106036269343116, 7344739871824441, 3, 5, 19546310083146356, 3, 15882634523935348, 11, 3, 7, 23, 3, 17, 5, 3, 13473426487346304, 7, 3, 5, 61, 3, 19274022483404874, 29, 3, 902446662508875, 349, 3, 67, 5, 3, 7, 401, 3, 5, 47, 3, 1550821872571986]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit16777 : primeBand 16777 values16777=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom16777 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 268433≤p) (hi : p<269969) : SquareGoal p := by
  apply primeBand_sound audit16777 pr mod (by omega)
  change p/16<16777+96
  omega
end PowerfulEuclid.Cube.Primitive
