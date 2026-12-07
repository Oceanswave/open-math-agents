import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [101, 3, 17, 5, 3, 7, 37, 3, 5, 517940011478, 3, 300780182131, 7, 3, 536493810519, 833539251179, 3, 288129442022, 5, 3, 13, 366960416631, 3, 5, 19, 3, 7, 11, 3, 437772878749, 53, 3, 304268563425, 5, 3, 47, 17, 3, 5, 140547607926, 3, 896162503294, 41, 3, 61, 59, 3, 7, 5, 3, 1009344889742, 103, 3, 5, 7, 3, 23, 119480349382, 3, 13, 11, 3, 19, 5, 3, 71, 625458316131, 3, 5, 414474363427, 3, 11, 13, 3, 43, 7, 3, 29, 5, 3, 37, 19, 3, 5, 83, 3, 490662256208, 17, 3, 7, 67, 3, 576440790564, 5, 3, 97, 7, 3, 5, 443088658824, 3, 101, 23, 3, 11, 61, 3, 860343461513, 5, 3, 7, 13, 3, 5, 1329731155459, 3, 31, 7, 3, 19, 277132672545, 3, 836742740734, 5, 3, 23, 11, 3]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨41,22629⟩ 1275 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi250001x41x1275 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 41<q) (mod : (41*q)%16=1) (lo : 10201≤q) (hi : q<11225) : SquareGoal (41*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<1275+128
  omega
end PowerfulEuclid.Cube.Primitive
