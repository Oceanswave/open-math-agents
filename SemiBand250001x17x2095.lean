import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [3, 41, 19, 3, 7, 53, 3, 67, 5, 3, 11, 7, 3, 5, 47, 3, 1194852921572, 61, 3, 13, 4575092912563, 3, 2825679704604, 5, 3, 7, 71, 3, 5, 1653197279461, 3, 73, 7, 3, 2793496083553, 4348219973629, 3, 37, 5, 3, 19, 23, 3, 5, 109, 3, 7, 971384660326, 3, 17, 131, 3, 89, 5, 3, 103, 2664219825594, 3, 5, 19, 3, 47, 4244598560668, 3, 23, 11, 3, 7, 5, 3, 2235571099610, 13, 3, 5, 7, 3, 11, 1158747428626, 3, 495973788296, 381967007090, 3, 3380414371203, 5, 3, 107, 2835523422027, 3, 5, 101, 3, 453406541773, 1098598343585, 3, 83, 7, 3, 13, 5, 3, 17, 3965648147344, 3, 5, 73, 3, 4592183586325, 79, 3, 7, 13, 3, 138415239720, 5, 3, 4438368765417, 7, 3, 5, 5054344366375, 3, 1952086371607, 4194334510779, 3, 41, 16348320788, 3, 29]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨17,4514⟩ 2095 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi250001x17x2095 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 17<q) (mod : (17*q)%16=1) (lo : 16761≤q) (hi : q<17785) : SquareGoal (17*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<2095+128
  omega
end PowerfulEuclid.Cube.Primitive
