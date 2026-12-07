import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values19945 : List ℕ := [11, 3, 439, 5018710578314806, 3, 17896943860590482, 23, 3, 7, 5, 3, 11, 8530887441785738, 3, 5, 7, 3, 31, 19, 3, 2498183635043755, 61, 3, 27894318238175863, 5, 3, 53, 13, 3, 5, 6158883844231291, 3, 83, 11, 3, 30529262964134956, 7, 3, 26502027837956605, 5, 3, 89, 199, 3, 5, 29, 3, 179, 17, 3, 7, 5339548327264042, 3, 13, 5, 3, 19, 7, 3, 5, 4864496596013550, 3, 4306550467339052, 113, 3, 17, 11, 3, 14180540243868163, 5, 3, 7, 25088510634330027, 3, 5, 19, 3, 11, 7, 3, 9704468198246919, 11375568210655913, 3, 12382839946087100, 5, 3, 41, 10431549988294202, 3, 5, 892417490451900, 3, 7, 22009413337831512, 3, 311]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit19945 : primeBand 19945 values19945=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom19945 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 319121≤p) (hi : p<320657) : SquareGoal p := by
  apply primeBand_sound audit19945 pr mod (by omega)
  change p/16<19945+96
  omega
end PowerfulEuclid.Cube.Primitive
