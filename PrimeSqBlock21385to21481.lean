import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values21385 : List ℕ := [577, 3, 17, 7, 3, 34604397033560442, 15762983028885723, 3, 101, 5, 3, 4526719246545586, 11, 3, 5, 23, 3, 7, 19095027038297124, 3, 14325080169345688, 25894746093409149, 3, 11, 5, 3, 29, 38459370214743125, 3, 5, 13, 3, 17822067400705891, 263, 3, 107, 17, 3, 7, 5, 3, 19, 39420070309459297, 3, 5, 7, 3, 139, 37819761493706398, 3, 193, 197, 3, 17, 5, 3, 11, 22670027902686702, 3, 5, 19, 3, 3653820255413170, 36551748248092354, 3, 31, 7, 3, 37, 5, 3, 211, 29648727124510107, 3, 5, 313, 3, 27019064006021604, 11, 3, 7, 41, 3, 28911417678866859, 5, 3, 83, 7, 3, 5, 27278687827892519, 3, 113, 4974571991626062, 3, 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit21385 : primeBand 21385 values21385=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom21385 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 342161≤p) (hi : p<343697) : SquareGoal p := by
  apply primeBand_sound audit21385 pr mod (by omega)
  change p/16<21385+96
  omega
end PowerfulEuclid.Cube.Primitive
