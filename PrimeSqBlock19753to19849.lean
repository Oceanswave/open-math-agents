import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values19753 : List ℕ := [317, 3, 17, 23679269667905129, 3, 11, 5, 3, 17756673286814, 27851464309269055, 3, 5, 31038895739827842, 3, 23, 211, 3, 19234874080052408, 7, 3, 19, 5, 3, 31, 13, 3, 5, 11, 3, 113, 61, 3, 7, 30310448836066921, 3, 37, 5, 3, 11, 7, 3, 5, 367, 3, 20660766971638376, 3530732639155880, 3, 3591269560068037, 22314435936817709, 3, 13, 5, 3, 7, 31, 3, 5, 21027859695316767, 3, 53, 7, 3, 107, 13, 3, 9837437623356006, 5, 3, 103, 239, 3, 5, 37, 3, 7, 281, 3, 19, 43, 3, 223, 5, 3, 23, 503, 3, 5, 17, 3, 13, 31718990586105939, 3, 29, 11, 3, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit19753 : primeBand 19753 values19753=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom19753 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 316049≤p) (hi : p<317585) : SquareGoal p := by
  apply primeBand_sound audit19753 pr mod (by omega)
  change p/16<19753+96
  omega
end PowerfulEuclid.Cube.Primitive
