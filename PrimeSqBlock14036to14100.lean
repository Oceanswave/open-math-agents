import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values14036 : List ℕ := [3, 107, 7, 3, 23, 31, 3, 17, 5, 3, 2225084360715597, 317, 3, 5, 47, 3, 7, 37, 3, 2113527523004726, 3882046894519739, 3, 5869532051664693, 5, 3, 10914933719452484, 329095544426972, 3, 5, 139, 3, 173, 2859788267941893, 3, 13, 11, 3, 7, 5, 3, 10757553809814936, 17, 3, 5, 7, 3, 11, 13, 3, 179, 23, 3, 53, 5, 3, 1433960213660076, 19, 3, 5, 109, 3, 47, 9722993496495789, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit14036 : primeBand 14036 values14036=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom14036 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 224577≤p) (hi : p<225601) : SquareGoal p := by
  apply primeBand_sound audit14036 pr mod (by omega)
  change p/16<14036+64
  omega
end PowerfulEuclid.Cube.Primitive
