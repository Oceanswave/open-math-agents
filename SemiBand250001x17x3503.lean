import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [5, 17, 3, 7, 5545093296853, 3, 67, 18525613133928, 3, 142193740774, 5, 3, 61, 23, 3, 5, 47, 3, 17, 19, 3, 11, 13488881191663, 3, 7, 5, 3, 31, 13, 3, 5, 7, 3, 6795848017044, 18864997379642, 3, 23, 127, 3, 43, 5, 3, 79, 11, 3, 5, 5333616316439, 3, 6198063099338, 157, 3, 17525258703911, 7, 3, 11, 5, 3, 19, 31, 3, 5, 19397478597588, 3, 47, 16466383247083, 3, 7, 13, 3, 17, 5, 3, 37, 7, 3, 5, 11, 3, 3438989089282, 1619816794932, 3, 53, 23, 3, 21842937735487, 5, 3, 7, 21260680454944, 3, 5, 1303751018673, 3, 13, 7, 3, 13806555490520, 83, 3, 13616063370208, 5, 3, 151, 17, 3, 5, 13, 3, 7, 11, 3, 29, 11402439020266, 3, 19, 5, 3, 13396474649195, 59, 3, 5, 79, 3, 21798889352726, 11411620633100, 3, 11683280128059, 113]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨17,4514⟩ 3503 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi250001x17x3503 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 17<q) (mod : (17*q)%16=1) (lo : 28025≤q) (hi : q<29049) : SquareGoal (17*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<3503+128
  omega
end PowerfulEuclid.Cube.Primitive
