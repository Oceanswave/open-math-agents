import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [41, 3, 2122228783, 16478757056, 3, 86218222387, 31, 3, 7, 5, 3, 89111351754, 100413825589, 3, 5, 7, 3, 19, 17, 3, 20156226798, 10526599101, 3, 33348605278, 5, 3, 47, 13, 3, 5, 11, 3, 64675914480, 59, 3, 17, 7, 3, 85232491520, 5, 3, 11, 111139029861, 3, 5, 6901691548, 3, 121341237805, 29, 3, 7, 71, 3, 13, 5, 3, 1439352045, 7, 3, 5, 77472330299, 3, 23, 11, 3, 5490723765]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨97,391944⟩ 579 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi250001x97x579 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 97<q) (mod : (97*q)%16=1) (lo : 4633≤q) (hi : q<5161) : SquareGoal (97*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<579+66
  omega
end PowerfulEuclid.Cube.Primitive
