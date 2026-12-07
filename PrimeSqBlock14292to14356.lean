import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values14292 : List ℕ := [347, 23, 3, 331, 7703648460406346, 3, 17, 5, 3, 19, 11, 3, 5, 2293635558021263, 3, 4828478412187426, 1137488006132457, 3, 1205173317153564, 7, 3, 11, 5, 3, 23, 13, 3, 5, 19, 3, 5348639133228619, 101, 3, 7, 9564752305113292, 3, 7951342793706611, 5, 3, 467, 7, 3, 5, 11, 3, 9240096865717095, 380915023611890, 3, 479, 269, 3, 13, 5, 3, 7, 7942696859486103, 3, 5, 1877497633595734, 3, 277, 7, 3, 683236194891730]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit14292 : primeBand 14292 values14292=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom14292 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 228673≤p) (hi : p<229697) : SquareGoal p := by
  apply primeBand_sound audit14292 pr mod (by omega)
  change p/16<14292+64
  omega
end PowerfulEuclid.Cube.Primitive
