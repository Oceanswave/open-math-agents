import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values13140 : List ℕ := [3449286227260030, 6709139201382823, 3, 23, 5, 3, 29, 11, 3, 5, 5126785728728308, 3, 163, 389, 3, 369381698357805, 7, 3, 11, 5, 3, 19, 197, 3, 5, 37, 3, 191, 59, 3, 7, 83, 3, 13, 5, 3, 17, 7, 3, 5, 11, 3, 8565799515198856, 3426729576113112, 3, 6196069862474558, 13, 3, 79, 5, 3, 7, 6448110685631793, 3, 5, 61, 3, 5067453803363034, 7, 3, 127, 3316612774371995, 3, 151]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit13140 : primeBand 13140 values13140=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom13140 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 210241≤p) (hi : p<211265) : SquareGoal p := by
  apply primeBand_sound audit13140 pr mod (by omega)
  change p/16<13140+64
  omega
end PowerfulEuclid.Cube.Primitive
