import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values12479 : List ℕ := [3, 233, 5102235590679721, 3, 928094257711255, 5, 3, 6174560846517890, 11, 3, 5, 337, 3, 7024312419108399, 1202482369617478, 3, 1942496592329183, 17, 3, 7, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit12479 : primeBand 12479 values12479=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom12479 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 199665≤p) (hi : p<200001) : SquareGoal p := by
  apply primeBand_sound audit12479 pr mod (by omega)
  change p/16<12479+21
  omega
end PowerfulEuclid.Cube.Primitive
