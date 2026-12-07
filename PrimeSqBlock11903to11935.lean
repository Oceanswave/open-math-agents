import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values11903 : List ℕ := [3, 5, 67, 3, 19, 4703122284986787, 3, 7, 6580259802409557, 3, 41, 5, 3, 1235039793788426, 7, 3, 5, 269, 3, 4797252084910027, 2783170474865509, 3, 13, 11, 3, 29, 5, 3, 7, 3464238966534626, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit11903 : primeBand 11903 values11903=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom11903 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 190449≤p) (hi : p<190961) : SquareGoal p := by
  apply primeBand_sound audit11903 pr mod (by omega)
  change p/16<11903+32
  omega
end PowerfulEuclid.Cube.Primitive
