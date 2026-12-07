import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values11871 : List ℕ := [11, 41, 3, 5, 7, 3, 307, 23, 3, 131, 6728585517606408, 3, 6634805962254770, 5, 3, 13, 89, 3, 5, 103, 3, 149, 11, 3, 601783592726930, 7, 3, 3594933756307775, 5, 3, 17, 31]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit11871 : primeBand 11871 values11871=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom11871 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 189937≤p) (hi : p<190449) : SquareGoal p := by
  apply primeBand_sound audit11871 pr mod (by omega)
  change p/16<11871+32
  omega
end PowerfulEuclid.Cube.Primitive
