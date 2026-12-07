import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values14804 : List ℕ := [3, 10155931130065586, 5767510687936475, 3, 7, 5, 3, 13, 4998181189844619, 3, 5, 7, 3, 954408908671031, 2590175913697594, 3, 59, 11635873323253622, 3, 487, 5, 3, 7818291084583475, 9513137347370107, 3, 5, 11, 3, 11516279988208356, 19, 3, 5050702225477658, 7, 3, 6440020969389321, 5, 3, 11, 17, 3, 5, 23, 3, 31, 353, 3, 7, 127, 3, 67, 5, 3, 251, 7, 3, 5, 73, 3, 401, 11, 3, 41, 8694582475888220, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit14804 : primeBand 14804 values14804=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom14804 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 236865≤p) (hi : p<237889) : SquareGoal p := by
  apply primeBand_sound audit14804 pr mod (by omega)
  change p/16<14804+64
  omega
end PowerfulEuclid.Cube.Primitive
