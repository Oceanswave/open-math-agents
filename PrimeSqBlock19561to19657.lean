import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values19561 : List ℕ := [7, 3, 10181358631634868, 5, 3, 37, 337, 3, 5, 521, 3, 7075275931193260, 43, 3, 7, 293, 3, 5654506485441810, 5, 3, 4231072480646333, 7, 3, 5, 17, 3, 79, 25798394503633048, 3, 31, 331, 3, 11, 5, 3, 7, 13533596389658382, 3, 5, 53, 3, 17, 7, 3, 73, 23, 3, 13, 5, 3, 24903376663813230, 167, 3, 5, 11, 3, 7, 13122982662814108, 3, 8960692238997214, 13, 3, 22276681417297905, 5, 3, 11, 71, 3, 5, 89, 3, 7787590762525620, 8589511815809225, 3, 3336867086087271, 17, 3, 7, 5, 3, 19492960488252030, 29, 3, 5, 7, 3, 13, 11, 3, 9924116056465127, 229, 3, 17, 5, 3, 18620115712556053]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit19561 : primeBand 19561 values19561=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom19561 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 312977≤p) (hi : p<314513) : SquareGoal p := by
  apply primeBand_sound audit19561 pr mod (by omega)
  change p/16<19561+96
  omega
end PowerfulEuclid.Cube.Primitive
