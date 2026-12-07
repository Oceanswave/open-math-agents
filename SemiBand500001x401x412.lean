import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [3, 5, 8560786309, 3, 1208188061, 47, 3, 7, 6958106859, 3, 11, 5, 3, 19, 7, 3, 5, 28485576789, 3, 34400426974, 14240200568, 3, 23, 59, 3, 13, 5, 3, 7, 28552589788, 3, 5, 11, 3, 43, 7, 3, 36682792427, 13, 3, 11090473660, 5, 3, 11, 41, 3, 5, 30150017832, 3, 7, 20608500730, 3, 47, 61, 3, 37, 5, 3, 24386488325, 15672493656, 3, 5]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨401,37850836⟩ 412 values=true := by decide +kernel
set_option maxRecDepth 44000 in
theorem semi500001x401x412 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 401<q) (mod : (401*q)%16=1) (lo : 3297≤q) (hi : q<3793) : SquareGoal (401*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by omega)
  change q/8<412+62
  omega
end PowerfulEuclid.Cube.Primitive
