import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values9663 : List ℕ := [7, 5, 3, 29, 137, 3, 5, 7, 3, 289489672091914, 3661951930651382, 3, 283, 13, 3, 568828979795981, 5, 3, 842348407976502, 11, 3, 5, 83, 3, 37, 1251242140210277, 3, 227, 7, 3, 11, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit9663 : primeBand 9663 values9663=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom9663 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 154609≤p) (hi : p<155121) : SquareGoal p := by
  apply primeBand_sound audit9663 pr mod (by omega)
  change p/16<9663+32
  omega
end PowerfulEuclid.Cube.Primitive
