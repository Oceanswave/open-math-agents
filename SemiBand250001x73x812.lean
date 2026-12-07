import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [73, 5, 3, 271804416108, 157299219744, 3, 5, 63456883695, 3, 93208152653, 116742003219, 3, 19, 7, 3, 13, 5, 3, 29, 61, 3, 5, 243176074272, 3, 130125527801, 37, 3, 7, 11, 3, 61210535187, 5, 3, 208153264805, 7, 3, 5, 41476557705, 3, 11, 17, 3, 205113965196, 190985967709, 3]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨73,91625⟩ 812 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi250001x73x812 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 73<q) (mod : (73*q)%16=1) (lo : 6497≤q) (hi : q<6857) : SquareGoal (73*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<812+45
  omega
end PowerfulEuclid.Cube.Primitive
