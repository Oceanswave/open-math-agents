import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values12564 : List ℕ := [5, 127, 3, 1813467398266570, 7, 3, 1886613791308568, 197, 3, 37, 5, 3, 311, 2426069185740084, 3, 5, 6253175789957729, 3, 7, 2464082862270161, 3, 61, 11, 3, 13, 5, 3, 19, 6793876107905026, 3, 5, 29, 3, 11, 17, 3, 449, 13, 3, 7, 5, 3, 101, 43, 3, 5, 7, 3, 373, 965517702466150, 3, 17, 97, 3, 1590067199048225, 5, 3, 5954676792122485, 4116787182227915, 3, 5, 5763963044411524, 3, 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit12564 : primeBand 12564 values12564=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom12564 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 201025≤p) (hi : p<202049) : SquareGoal p := by
  apply primeBand_sound audit12564 pr mod (by omega)
  change p/16<12564+64
  omega
end PowerfulEuclid.Cube.Primitive
