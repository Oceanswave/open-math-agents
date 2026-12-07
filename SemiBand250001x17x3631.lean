import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [3, 7, 5, 3, 13, 19, 3, 5, 7, 3, 15815004961740, 19579325911295, 3, 10720619276196, 11, 3, 163, 5, 3, 23614856135276, 16865025052481, 3, 5, 23, 3, 11, 17, 3, 73, 7, 3, 5265352076753, 5, 3, 109, 139, 3, 5, 149, 3, 43, 29, 3, 7, 5381617779365, 3]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨17,4514⟩ 3631 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi250001x17x3631 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 17<q) (mod : (17*q)%16=1) (lo : 29049≤q) (hi : q<29417) : SquareGoal (17*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<3631+46
  omega
end PowerfulEuclid.Cube.Primitive
