import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [3, 165369709, 35876153, 3, 192585305, 5, 3, 148549504, 11, 3, 5, 143276925, 3, 13, 17, 3, 23, 7, 3, 11, 5, 3, 111519358, 178618110, 3, 5, 13, 3, 208395403, 19, 3, 7, 29, 3, 311671858, 5]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨577,41787885⟩ 73 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi250001x577x73 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 577<q) (mod : (577*q)%16=1) (lo : 585≤q) (hi : q<873) : SquareGoal (577*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<73+36
  omega
end PowerfulEuclid.Cube.Primitive
