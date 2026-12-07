import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [8955122065, 11698901012, 3, 53, 7, 3, 16684867651, 5, 3, 17, 11, 3, 5, 8560786309, 3, 1208188061, 47, 3, 7, 6958106859, 3, 11, 5, 3, 19, 7, 3, 5, 28485576789, 3, 34400426974, 14240200568, 3, 23, 59, 3, 13, 5]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨433,37219735⟩ 401 values=true := by decide +kernel
set_option maxRecDepth 44000 in
theorem semi500001x433x401 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 433<q) (mod : (433*q)%16=1) (lo : 3209≤q) (hi : q<3513) : SquareGoal (433*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by omega)
  change q/8<401+38
  omega
end PowerfulEuclid.Cube.Primitive
